import { useState, useRef, useMemo, useEffect, useCallback } from "react";

/* ═══════════════════════════════════════════════════════════
   CANVAS PRESETS
   All dimensions in viewBox units (virtual px at full res).
   The SVG scales to fit the viewport — coordinates stay fixed.
═══════════════════════════════════════════════════════════ */
const PRESETS = {
  '16:9': { w: 1920, h: 1080 },
  '9:16': { w: 1080, h: 1920 },
  '1:1':  { w: 1080, h: 1080 },
  '4:3':  { w: 1440, h: 1080 },
  '3:4':  { w: 1080, h: 1440 },
  '2:3':  { w: 1080, h: 1620 },
  '3:2':  { w: 1620, h: 1080 },
};

/* ═══════════════════════════════════════════════════════════
   ALGORITHMS  —  identical to Signum Manus, copy/reuse freely
═══════════════════════════════════════════════════════════ */

/** Multi-pass weighted moving average — removes input jitter */
function streamline(pts, passes) {
  if (passes === 0 || pts.length < 3) return pts;
  let r = pts;
  for (let p = 0; p < passes; p++) {
    const s = [r[0]];
    for (let i = 1; i < r.length - 1; i++)
      s.push({ x:(r[i-1].x+r[i].x*2+r[i+1].x)/4, y:(r[i-1].y+r[i].y*2+r[i+1].y)/4, t:r[i].t });
    s.push(r[r.length-1]);
    r = s;
  }
  return r;
}

/** Ramer–Douglas–Peucker point reduction */
function rdp(pts, eps) {
  if (pts.length <= 2) return pts;
  const sqd = (p,a,b) => {
    let x=a.x,y=a.y,dx=b.x-x,dy=b.y-y;
    if(dx||dy){const t=((p.x-x)*dx+(p.y-y)*dy)/(dx*dx+dy*dy);if(t>1){x=b.x;y=b.y}else if(t>0){x+=dx*t;y+=dy*t}}
    return (p.x-x)**2+(p.y-y)**2;
  };
  const sq=eps*eps, res=[pts[0]];
  const go=(f,l)=>{let mx=sq,idx=-1;
    for(let i=f+1;i<l;i++){const d=sqd(pts[i],pts[f],pts[l]);if(d>mx){mx=d;idx=i}}
    if(idx>-1){if(idx-f>1)go(f,idx);res.push(pts[idx]);if(l-idx>1)go(idx,l)}};
  go(0,pts.length-1); res.push(pts[pts.length-1]);
  return res;
}

/** Catmull-Rom → cubic bézier SVG path string */
function toBezier(pts, sm=0.2) {
  if(!pts?.length) return '';
  if(pts.length===1) return `M${pts[0].x},${pts[0].y}`;
  const cp=(c,p,n,rev)=>{
    const px=p||c,nx=n||c;
    const a=Math.atan2(nx.y-px.y,nx.x-px.x)+(rev?Math.PI:0);
    const l=Math.hypot(nx.x-px.x,nx.y-px.y)*sm;
    return[+(c.x+Math.cos(a)*l).toFixed(2),+(c.y+Math.sin(a)*l).toFixed(2)];
  };
  return pts.reduce((d,p,i,a)=>{
    if(!i) return `M${+p.x.toFixed(2)},${+p.y.toFixed(2)}`;
    const[c1x,c1y]=cp(a[i-1],a[i-2],p),[c2x,c2y]=cp(p,a[i-1],a[i+1],true);
    return `${d}C${c1x},${c1y} ${c2x},${c2y} ${+p.x.toFixed(2)},${+p.y.toFixed(2)}`;
  },'');
}

function svgLen(d) {
  try{const p=document.createElementNS('http://www.w3.org/2000/svg','path');p.setAttribute('d',d);return p.getTotalLength()||0}catch{return 0}
}

const chainLen = pts => pts.reduce((s,p,i)=>i?s+Math.hypot(p.x-pts[i-1].x,p.y-pts[i-1].y):0,0);

/** Build CSS linear() timing function for a single stroke with optional intro/outro easing */
function buildStrokeLinear(stroke, n=24, inEase=0, outEase=0) {
  const t0=stroke[0].t, t1=stroke.at(-1).t, span=t1-t0;
  if(!span) return 'linear(0,1)';
  let dist=0;
  const rLen=chainLen(stroke);
  const pairs=stroke.map((p,pi)=>{
    if(pi>0) dist+=Math.hypot(p.x-stroke[pi-1].x,p.y-stroke[pi-1].y);
    return{t:(p.t-t0)/span, v:rLen?dist/rLen:pi/(stroke.length-1)};
  });
  const raw=[];
  for(let i=0;i<=n;i++){
    const t=i/n; let v=pairs.at(-1).v;
    for(let j=0;j<pairs.length-1;j++){
      const[a,b]=[pairs[j],pairs[j+1]];
      if(t>=a.t&&t<=b.t){v=a.v+(b.t>a.t?(t-a.t)/(b.t-a.t):0)*(b.v-a.v);break}
    }
    raw.push(Math.min(1,Math.max(0,v)));
  }
  const D=0.3;
  const stops=raw.map((v,i)=>{
    const t=i/n;
    if(inEase>0&&t<=D){const lt=t/D,ev=raw[Math.round(D*n)];return ev*Math.pow(lt,1+inEase*2)}
    if(outEase>0&&t>=1-D){const lt=(t-(1-D))/D,sv=raw[Math.round((1-D)*n)];return sv+(1-sv)*Math.pow(lt,1/(1+outEase*2))}
    return v;
  });
  return `linear(${stops.map((v,i)=>i===0||i===n?v.toFixed(4):`${v.toFixed(4)} ${(i/n*100).toFixed(1)}%`).join(',')})`;
}

/* ═══════════════════════════════════════════════════════════
   GRID OVERLAY  —  guide only, never included in export
   2×2 = centre crosshair (lines at 50%)
   3×3 = rule of thirds (33%, 66%) + heavy centre
   4×4 = quarters (25%, 75%) + heavy centre
═══════════════════════════════════════════════════════════ */
function GridOverlay({ type, w, h, color, opacity }) {
  if (type === 'none') return null;
  const base = Math.max(w, h) * 0.0007;
  const thin  = { stroke:color, strokeWidth:base,     opacity, fill:'none' };
  const thick = { stroke:color, strokeWidth:base*2.2, opacity, fill:'none' };
  const lines = [];

  // Centre crosshair — always present in any grid type
  lines.push(
    <line key="hc" x1={0}   y1={h/2} x2={w}   y2={h/2} {...thick} />,
    <line key="vc" x1={w/2} y1={0}   x2={w/2} y2={h}   {...thick} />,
  );

  const divs = { '3x3':3, '4x4':4 }[type];
  if (divs) {
    for (let i = 1; i < divs; i++) {
      const x = w*i/divs, y = h*i/divs;
      if (Math.abs(x - w/2) > 2) lines.push(<line key={`v${i}`} x1={x} y1={0} x2={x} y2={h} {...thin}/>);
      if (Math.abs(y - h/2) > 2) lines.push(<line key={`h${i}`} x1={0} y1={y} x2={w} y2={y} {...thin}/>);
    }
  }
  return <>{lines}</>;
}

/* ═══════════════════════════════════════════════════════════
   THEME
═══════════════════════════════════════════════════════════ */
const C = {
  surface:     '#2e2b27',   // dark warm work surface — paper floats on it
  canvas:      '#ffffff',
  panelBg:     '#f0ede8',
  headerBg:    '#e8e5e0',
  border:      '#c8c4bc',
  text:        '#1c1a17',
  sub:         '#4a4640',
  dim:         '#7a746c',
  btnDark:     '#1c1a17',
  btnDarkTxt:  '#f5f3ef',
  btnLight:    '#ffffff',
  code:        '#e4e1da',
  tabActive:   '#ffffff',
  panBadge:    '#2563eb',
};
const MONO = "'JetBrains Mono','Fira Code','Courier New',monospace";

/* ═══════════════════════════════════════════════════════════
   UI ATOMS
═══════════════════════════════════════════════════════════ */

const SH = ({label,mt=0}) => (
  <div style={{fontSize:9,letterSpacing:'0.14em',color:C.dim,textTransform:'uppercase',
    fontFamily:MONO,marginBottom:10,marginTop:mt}}>
    {label}
  </div>
);
const HR = ({mt=14,mb=14}) => <div style={{borderTop:`1px solid ${C.border}`,marginTop:mt,marginBottom:mb}}/>;

function SliderRow({label,value,min,max,step,fmt,onChange}) {
  return (
    <div style={{marginBottom:11}}>
      <div style={{display:'flex',justifyContent:'space-between',marginBottom:4}}>
        <span style={{fontSize:10,color:C.sub,fontFamily:MONO}}>{label}</span>
        <span style={{fontSize:10,color:C.text,fontFamily:MONO,fontWeight:700}}>{fmt(value)}</span>
      </div>
      <input type="range" min={min} max={max} step={step} value={value}
        onChange={e=>onChange(parseFloat(e.target.value))} style={{width:'100%',cursor:'pointer'}}/>
    </div>
  );
}

function Swatch({label,value,onChange}) {
  const ref = useRef(null);
  return (
    <div style={{display:'flex',alignItems:'center',justifyContent:'space-between',marginBottom:11}}>
      <span style={{fontSize:10,color:C.sub,fontFamily:MONO}}>{label}</span>
      <div style={{display:'flex',alignItems:'center',gap:8}}>
        <span style={{fontSize:9,color:C.dim,fontFamily:MONO}}>{value}</span>
        <button onClick={()=>ref.current?.click()} style={{
          width:22,height:22,borderRadius:'50%',background:value,
          border:`2px solid ${C.border}`,cursor:'pointer',padding:0,
          boxShadow:'0 1px 4px rgba(0,0,0,0.2)',flexShrink:0,
        }}/>
        <input ref={ref} type="color" value={value} onChange={e=>onChange(e.target.value)}
          style={{position:'absolute',opacity:0,width:0,height:0,pointerEvents:'none'}}/>
      </div>
    </div>
  );
}

function Seg({options, value, onChange, cols=null}) {
  return (
    <div style={{
      display:'grid',
      gridTemplateColumns:cols?`repeat(${cols},1fr)`:`repeat(${options.length},1fr)`,
      gap:3,marginBottom:11,
    }}>
      {options.map(([val,lbl])=>(
        <button key={val} onClick={()=>onChange(val)} style={{
          padding:'6px 2px',fontSize:8,borderRadius:2,fontFamily:MONO,
          background:value===val?C.btnDark:C.btnLight,
          border:`1px solid ${value===val?C.btnDark:C.border}`,
          color:value===val?C.btnDarkTxt:C.sub,
          cursor:'pointer',letterSpacing:'0.05em',textTransform:'uppercase',lineHeight:1.3,
        }}>{lbl}</button>
      ))}
    </div>
  );
}

function Btn({onClick,disabled,dark,active,pill,small,children,style={}}) {
  const bg = active ? C.panBadge : dark ? (disabled?'#bbb':C.btnDark) : C.btnLight;
  const bd = active ? C.panBadge : dark ? (disabled?'#bbb':C.btnDark) : C.border;
  const cl = active ? '#fff' : dark ? (disabled?'#888':C.btnDarkTxt) : (disabled?'#aaa':C.text);
  return (
    <button onClick={onClick} disabled={disabled} style={{
      padding: small?'8px 12px':'8px 0',
      width: small?'auto':'100%',
      borderRadius: pill?20:3,
      fontFamily:MONO, background:bg, border:`1px solid ${bd}`, color:cl,
      cursor:disabled?'not-allowed':'pointer',
      fontSize:10, letterSpacing:'0.06em', marginBottom:small?0:5,
      transition:'all 0.15s', lineHeight:1, ...style,
    }}>{children}</button>
  );
}

/* ═══════════════════════════════════════════════════════════
   MAIN COMPONENT
═══════════════════════════════════════════════════════════ */
export default function Linea() {
  const containerRef = useRef(null);
  const workAreaRef  = useRef(null);
  const svgRef       = useRef(null);
  const fileRef      = useRef(null);
  const panAnchor    = useRef(null); // {sx,sy,cx,cy} for drag-to-pan

  /* Layout */
  const [narrow,    setNarrow]    = useState(typeof window!=='undefined'?window.innerWidth<700:false);
  const [mobileTab, setMobileTab] = useState('setup');
  const [displaySz, setDisplaySz] = useState({w:0,h:0}); // canvas element size in screen px

  /* Canvas */
  const [preset, setPreset] = useState('16:9');
  const { w: CW, h: CH } = PRESETS[preset]; // CW/CH = viewBox dimensions

  /* Reference image */
  const [imgData,   setImgData]   = useState(null);  // {url,nw,nh}
  const [imgCX,     setImgCX]     = useState(0);     // centre X in viewBox units
  const [imgCY,     setImgCY]     = useState(0);     // centre Y in viewBox units
  const [imgScale,  setImgScale]  = useState(1);     // zoom multiplier on top of cover scale
  const [imgOpac,   setImgOpac]   = useState(0.35);
  const [panMode,   setPanMode]   = useState(false); // draw vs pan image
  const [dragging,  setDragging]  = useState(false);

  /* Guides */
  const [gridType,    setGridType]    = useState('none'); // none | 2x2 | 3x3 | 4x4
  const [guideColor,  setGuideColor]  = useState('#3b82f6');
  const [guideOpac,   setGuideOpac]   = useState(0.55);

  /* Stroke history */
  const [strokes,   setStrokes]   = useState([]);
  const [undoStack, setUndoStack] = useState([]);
  const [redoStack, setRedoStack] = useState([]);
  const [live,      setLive]      = useState(null);
  const [inking,    setInking]    = useState(false);

  /* Stroke settings */
  const [strmln,  setStrmln]  = useState(3);
  const [simp,    setSimp]    = useState(1.5);
  const [bsm,     setBsm]     = useState(0.2);
  const [weight,  setWeight]  = useState(4);     // SVG stroke-width in viewBox units
  const [inkColor,setInkColor]= useState('#111111');

  /* Animation */
  const [spd,       setSpd]       = useState(1.0);
  const [dly,       setDly]       = useState(0.5);
  const [gapFactor, setGapFactor] = useState(1.0);
  const [maxDur,    setMaxDur]    = useState(0);
  const [inEase,    setInEase]    = useState(0);
  const [outEase,   setOutEase]   = useState(0);
  const [animKey,    setAnimKey]    = useState(0);
  const [previewing, setPreviewing] = useState(false);

  /* Export */
  const [copied,       setCopied]       = useState(false);
  const [showModal,    setShowModal]    = useState(false);

  /* ── Image geometry helpers ──────────────────────────────────── */
  const coverScale = imgData ? Math.max(CW/imgData.nw, CH/imgData.nh) : 1;
  const imgW = imgData ? imgData.nw * coverScale * imgScale : 0;
  const imgH = imgData ? imgData.nh * coverScale * imgScale : 0;

  /* ── Display size — ResizeObserver on work area ──────────────── */
  useEffect(() => {
    const calc = () => {
      if (!workAreaRef.current) return;
      const { width, height } = workAreaRef.current.getBoundingClientRect();
      const pad = narrow ? 8 : 52;
      const s = Math.min((width - pad) / CW, (height - pad) / CH);
      if (s > 0) setDisplaySz({ w: Math.round(CW*s), h: Math.round(CH*s) });
    };
    const ro = new ResizeObserver(calc);
    if (workAreaRef.current) ro.observe(workAreaRef.current);
    calc();
    return () => ro.disconnect();
  }, [CW, CH, narrow]);

  /* ── Narrow breakpoint ───────────────────────────────────────── */
  useEffect(() => {
    const ro = new ResizeObserver(e => setNarrow(e[0].contentRect.width < 700));
    if (containerRef.current) ro.observe(containerRef.current);
    return () => ro.disconnect();
  }, []);

  /* ── Scroll-to-zoom image in pan mode ────────────────────────── */
  useEffect(() => {
    const el = svgRef.current;
    if (!el) return;
    const onWheel = e => {
      if (!panMode || !imgData) return;
      e.preventDefault();
      setImgScale(s => Math.max(0.05, Math.min(10, s * (e.deltaY < 0 ? 1.06 : 0.94))));
    };
    el.addEventListener('wheel', onWheel, { passive:false });
    return () => el.removeEventListener('wheel', onWheel);
  }, [panMode, imgData]);

  /* ── Undo / Redo ─────────────────────────────────────────────── */
  const undo = useCallback(() => {
    if (!undoStack.length) return;
    setRedoStack(r=>[strokes,...r]); setStrokes(undoStack.at(-1)); setUndoStack(u=>u.slice(0,-1)); setPreviewing(false);
  }, [undoStack, strokes]);

  const redo = useCallback(() => {
    if (!redoStack.length) return;
    setUndoStack(u=>[...u,strokes]); setStrokes(redoStack[0]); setRedoStack(r=>r.slice(1)); setPreviewing(false);
  }, [redoStack, strokes]);

  useEffect(() => {
    const h = e => {
      if ((e.ctrlKey||e.metaKey)&&e.key==='z'&&!e.shiftKey){e.preventDefault();undo()}
      if ((e.ctrlKey||e.metaKey)&&(e.key==='y'||(e.key==='z'&&e.shiftKey))){e.preventDefault();redo()}
    };
    window.addEventListener('keydown', h);
    return () => window.removeEventListener('keydown', h);
  }, [undo, redo]);

  const pushStroke = useCallback((stroke) => {
    setUndoStack(u=>[...u,strokes]); setRedoStack([]); setStrokes(s=>[...s,stroke]);
  }, [strokes]);

  const doErase = useCallback(() => {
    if (!strokes.length) return;
    setUndoStack(u=>[...u,strokes]); setRedoStack([]); setStrokes([]); setLive(null); setPreviewing(false);
  }, [strokes]);

  /* ── Screen → viewBox coordinate transform ───────────────────── */
  const toVB = (clientX, clientY) => {
    const r = svgRef.current.getBoundingClientRect();
    return { x: (clientX - r.left) / r.width * CW, y: (clientY - r.top) / r.height * CH };
  };
  const getXY = e => {
    const src = e.touches?.[0] ?? e;
    return { ...toVB(src.clientX, src.clientY), t: Date.now() };
  };

  /* ── Pointer events ──────────────────────────────────────────── */
  const onDown = e => {
    e.preventDefault();
    if (panMode && imgData) {
      const src = e.touches?.[0] ?? e;
      panAnchor.current = { sx:src.clientX, sy:src.clientY, cx:imgCX, cy:imgCY };
      setDragging(true);
    } else if (!panMode) {
      setPreviewing(false); setLive([getXY(e)]); setInking(true);
    }
  };
  const onMove = e => {
    e.preventDefault();
    if (panMode && dragging && panAnchor.current && svgRef.current) {
      const src = e.touches?.[0] ?? e;
      const r = svgRef.current.getBoundingClientRect();
      setImgCX(panAnchor.current.cx + (src.clientX - panAnchor.current.sx) * (CW/r.width));
      setImgCY(panAnchor.current.cy + (src.clientY - panAnchor.current.sy) * (CH/r.height));
    } else if (!panMode && inking) {
      setLive(p => [...p, getXY(e)]);
    }
  };
  const onUp = e => {
    e.preventDefault();
    if (panMode) { setDragging(false); panAnchor.current = null; }
    else if (inking) {
      setLive(p => { if (p?.length > 1) pushStroke(p); return null; });
      setInking(false);
    }
  };

  /* ── Preset change — resets strokes & re-centres image ───────── */
  const changePreset = p => {
    setPreset(p);
    setStrokes([]); setUndoStack([]); setRedoStack([]); setLive(null); setPreviewing(false);
    const { w, h } = PRESETS[p];
    setImgCX(w/2); setImgCY(h/2); setImgScale(1);
  };

  /* ── Image upload ────────────────────────────────────────────── */
  const onFileChange = e => {
    const file = e.target.files?.[0];
    if (!file) return;
    const url = URL.createObjectURL(file);
    const img = new window.Image();
    img.onload = () => {
      setImgData({ url, nw:img.naturalWidth, nh:img.naturalHeight });
      setImgCX(CW/2); setImgCY(CH/2); setImgScale(1); setImgOpac(0.35);
      setPanMode(false);
    };
    img.src = url;
    e.target.value = '';
  };

  /* ── Computed stroke animation data ──────────────────────────── */
  const computed = useMemo(() => {
    if (!strokes.length) return null;
    let cursor = dly;
    const strokeData = strokes.map((stroke, si) => {
      const path = toBezier(rdp(streamline(stroke, strmln), simp), bsm);
      const len  = svgLen(path);
      // Add compressed gap before this stroke (gap = idle time between strokes)
      if (si > 0) {
        const rawGapS = (stroke[0].t - strokes[si - 1].at(-1).t) / 1000;
        cursor += (rawGapS * gapFactor) / spd;
      }
      const animDelay = cursor;
      // Cap raw drawing time if maxDur is set; strokes shorter than cap are unaffected
      const rawDurS   = (stroke.at(-1).t - stroke[0].t) / 1000;
      const cappedDur = maxDur > 0 ? Math.min(rawDurS, maxDur) : rawDurS;
      const duration  = Math.max(0.06, cappedDur) / spd;
      cursor += duration;
      const timing = buildStrokeLinear(stroke, 24,
        si === 0                ? inEase  : 0,
        si === strokes.length-1 ? outEase : 0);
      return { path, len, animDelay, duration, timing };
    });
    const last = strokeData.at(-1);
    return { strokeData, totalDur: (last.animDelay + last.duration).toFixed(2) };
  }, [strokes, strmln, simp, bsm, spd, dly, gapFactor, maxDur, inEase, outEase]);

  const livePath = live?.length > 1 ? toBezier(live, bsm) : null;

  /* ── SVG + CSS export — strokes only, no image, no guides ───── */
  const svgCode = computed ? (() => {
    const { strokeData } = computed;
    const css = [
      '@keyframes draw { to { stroke-dashoffset: 0; } }',
      ...strokeData.map((s,i) => {
        const d = (s.len + weight + 2).toFixed(2);
        return `.s${i}{stroke-dasharray:${d};stroke-dashoffset:${d};`+
          `animation:draw ${s.duration.toFixed(3)}s ${s.animDelay.toFixed(3)}s ${s.timing} forwards}`;
      })
    ].join('\n    ');
    const paths = strokeData.map((s,i) =>
      `  <path class="s${i}" d="${s.path}" stroke="${inkColor}" fill="none"\n`+
      `    stroke-width="${weight}" stroke-linecap="round" stroke-linejoin="round"/>`
    ).join('\n');
    return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${CW} ${CH}" width="${CW}" height="${CH}">\n`+
           `  <style>\n    ${css}\n  </style>\n${paths}\n</svg>`;
  })() : '';

  /* ── Copy with 3-level fallback ──────────────────────────────── */
  const doCopy = () => {
    if (!svgCode) return;
    const ok = () => { setCopied(true); setTimeout(()=>setCopied(false), 2500); };
    const fallback = () => {
      try {
        const ta = document.createElement('textarea');
        ta.value = svgCode; ta.style.cssText = 'position:fixed;top:0;left:0;opacity:0;pointer-events:none';
        document.body.appendChild(ta); ta.focus(); ta.select();
        if (document.execCommand('copy')) ok(); else setShowModal(true);
        document.body.removeChild(ta);
      } catch { setShowModal(true); }
    };
    navigator.clipboard?.writeText(svgCode).then(ok).catch(fallback) ?? fallback();
  };

  /* ═══════════════════════════════════════════════════════════════
     CONTROL BLOCKS  —  shared between desktop panel + mobile tabs
  ═══════════════════════════════════════════════════════════════ */

  const setupControls = (
    <>
      <SH label="canvas ratio"/>
      <Seg cols={4} value={preset} onChange={changePreset}
        options={Object.keys(PRESETS).map(k=>[k,k])}/>
      <div style={{fontSize:9,color:C.dim,fontFamily:MONO,marginBottom:12,marginTop:-6}}>
        {CW} × {CH}px viewBox
      </div>

      <HR mt={4} mb={12}/>
      <SH label="reference image"/>

      <input ref={fileRef} type="file" accept="image/*" onChange={onFileChange} style={{display:'none'}}/>
      <Btn onClick={()=>fileRef.current?.click()}>
        {imgData ? '↑ replace image' : '↑ upload reference image'}
      </Btn>

      {imgData && (<>
        <div style={{display:'flex',gap:5,marginBottom:11}}>
          <Btn onClick={()=>setPanMode(false)} small style={{flex:1}} dark={!panMode}>✏ draw</Btn>
          <Btn onClick={()=>setPanMode(true)}  small style={{flex:1}} active={panMode}>✋ pan</Btn>
        </div>
        <SliderRow label="opacity" value={imgOpac} min={0.05} max={1} step={0.05}
          fmt={v=>`${Math.round(v*100)}%`} onChange={setImgOpac}/>
        <SliderRow label="zoom" value={imgScale} min={0.05} max={6} step={0.05}
          fmt={v=>`${v.toFixed(2)}×`} onChange={setImgScale}/>
        <div style={{display:'flex',gap:5,marginBottom:6}}>
          <Btn onClick={()=>{setImgCX(CW/2);setImgCY(CH/2);setImgScale(1);}} small style={{flex:1}}>
            ↺ reset
          </Btn>
          <Btn onClick={()=>{setImgData(null);setPanMode(false);}} small style={{flex:1}}>
            × remove
          </Btn>
        </div>
        <div style={{fontSize:8,color:C.dim,fontFamily:MONO,lineHeight:1.8,marginBottom:8}}>
          pan mode: drag to reposition · scroll to zoom
        </div>
      </>)}

      <HR mt={4} mb={12}/>
      <SH label="guides"/>
      <Seg value={gridType} onChange={setGridType}
        options={[['none','none'],['2x2','2×2'],['3x3','3×3'],['4x4','4×4']]}/>
      {gridType !== 'none' && (<>
        <SliderRow label="opacity" value={guideOpac} min={0.1} max={1} step={0.05}
          fmt={v=>`${Math.round(v*100)}%`} onChange={setGuideOpac}/>
        <Swatch label="colour" value={guideColor} onChange={setGuideColor}/>
      </>)}
    </>
  );

  const strokeControls = (
    <>
      <SliderRow label="streamline" value={strmln} min={0} max={10} step={1}
        fmt={v=>v===0?'off':`${v}×`} onChange={setStrmln}/>
      <SliderRow label="simplify" value={simp} min={0} max={5} step={0.1}
        fmt={v=>v.toFixed(1)} onChange={setSimp}/>
      <SliderRow label="smooth" value={bsm} min={0} max={0.5} step={0.01}
        fmt={v=>v.toFixed(2)} onChange={setBsm}/>
      <SliderRow label="weight" value={weight} min={1} max={40} step={0.5}
        fmt={v=>`${v}`} onChange={setWeight}/>
      <Swatch label="ink colour" value={inkColor} onChange={setInkColor}/>
    </>
  );

  const animControls = (
    <>
      <SliderRow label="speed" value={spd} min={0.2} max={3} step={0.1}
        fmt={v=>`${v.toFixed(1)}×`} onChange={setSpd}/>
      <SliderRow label="delay" value={dly} min={0} max={3} step={0.1}
        fmt={v=>`${v.toFixed(1)}s`} onChange={setDly}/>
      <SliderRow label="gap" value={gapFactor} min={0} max={1} step={0.05}
        fmt={v=>v===1?'natural':`${Math.round(v*100)}%`} onChange={setGapFactor}/>
      <SliderRow label="max stroke" value={maxDur} min={0} max={5} step={0.1}
        fmt={v=>v===0?'off':`${v.toFixed(1)}s`} onChange={setMaxDur}/>
      <HR mt={10}/>
      <SliderRow label="ease in" value={inEase} min={0} max={3} step={0.1}
        fmt={v=>v===0?'off':v.toFixed(1)} onChange={setInEase}/>
      <SliderRow label="ease out" value={outEase} min={0} max={3} step={0.1}
        fmt={v=>v===0?'off':v.toFixed(1)} onChange={setOutEase}/>
    </>
  );

  /* ═══════════════════════════════════════════════════════════════
     SVG CANVAS
  ═══════════════════════════════════════════════════════════════ */
  const canvasEl = (
    <div ref={workAreaRef} style={{
      flex:1, display:'flex', alignItems:'center', justifyContent:'center',
      background:C.surface, overflow:'hidden', position:'relative', minHeight:0,
    }}>
      {/* Pan mode indicator */}
      {panMode && (
        <div style={{
          position:'absolute', top:14, left:'50%', transform:'translateX(-50%)',
          background:C.panBadge, color:'#fff', padding:'5px 16px',
          borderRadius:20, fontSize:10, fontFamily:MONO, zIndex:10, pointerEvents:'none',
          letterSpacing:'0.06em', boxShadow:'0 2px 12px rgba(37,99,235,0.45)',
        }}>
          ✋ PAN MODE — drag to reposition · scroll to zoom
        </div>
      )}

      {/* Canvas */}
      {displaySz.w > 0 && (
        <div style={{
          width:displaySz.w, height:displaySz.h, position:'relative', flexShrink:0,
          boxShadow:'0 12px 56px rgba(0,0,0,0.55), 0 2px 8px rgba(0,0,0,0.35)',
        }}>
          <svg
            ref={svgRef}
            viewBox={`0 0 ${CW} ${CH}`}
            style={{width:'100%',height:'100%',display:'block',touchAction:'none',
              cursor: panMode ? (dragging?'grabbing':'grab') : 'crosshair'}}
            onMouseDown={onDown} onMouseMove={onMove} onMouseUp={onUp} onMouseLeave={onUp}
            onTouchStart={onDown} onTouchMove={onMove} onTouchEnd={onUp}
          >
            <defs>
              <clipPath id="cvclip">
                <rect x={0} y={0} width={CW} height={CH}/>
              </clipPath>
            </defs>

            {/* 1 — White canvas */}
            <rect x={0} y={0} width={CW} height={CH} fill={C.canvas}/>

            {/* 2 — Reference image (guide only, NOT in export) */}
            {imgData && imgW > 0 && (
              <image
                href={imgData.url}
                x={imgCX - imgW/2} y={imgCY - imgH/2}
                width={imgW} height={imgH}
                opacity={imgOpac}
                clipPath="url(#cvclip)"
                preserveAspectRatio="none"
              />
            )}

            {/* 3 — Grid guides (NOT in export) */}
            <GridOverlay type={gridType} w={CW} h={CH} color={guideColor} opacity={guideOpac}/>

            {/* 4 — Completed strokes (static) */}
            {!previewing && computed?.strokeData.map((s,i) => (
              <path key={i} d={s.path} fill="none" stroke={inkColor}
                strokeWidth={weight} strokeLinecap="round" strokeLinejoin="round"/>
            ))}

            {/* 5 — Live stroke */}
            {livePath && (
              <path d={livePath} fill="none" stroke={inkColor}
                strokeWidth={weight} strokeLinecap="round" strokeLinejoin="round" opacity={0.5}/>
            )}

            {/* 6 — Sequential animated preview */}
            {previewing && computed && computed.strokeData.map((s,i) => (
              <path
                key={`a${animKey}-${i}`}
                d={s.path} fill="none" stroke={inkColor}
                strokeWidth={weight} strokeLinecap="round" strokeLinejoin="round"
                style={{
                  strokeDasharray:  s.len + weight + 2,
                  strokeDashoffset: s.len + weight + 2,
                  animation:`linea_draw ${s.duration.toFixed(3)}s ${s.animDelay.toFixed(3)}s ${s.timing} forwards`,
                }}
              />
            ))}
          </svg>
        </div>
      )}

      {/* Status strip */}
      <div style={{
        position:'absolute', bottom:0, left:0, right:0, padding:'5px 14px',
        background:'rgba(46,43,39,0.82)', backdropFilter:'blur(4px)',
        display:'flex', justifyContent:'space-between',
        fontSize:9, color:'rgba(240,237,232,0.65)', letterSpacing:'0.08em', fontFamily:MONO,
      }}>
        <span>LINEA · {preset} · {CW}×{CH}</span>
        {computed
          ? <span>{strokes.length} stroke{strokes.length!==1?'s':''} · {computed.totalDur}s</span>
          : <span>{imgData ? 'image loaded — start drawing' : 'draw or upload a reference image'}</span>
        }
      </div>
    </div>
  );

  /* ═══════════════════════════════════════════════════════════════
     EXPORT BLOCK  —  shared
  ═══════════════════════════════════════════════════════════════ */
  const exportBlock = (
    <>
      <Btn onClick={doCopy} disabled={!computed} dark={copied}>
        {copied ? '✓  Code Copied!' : 'Copy SVG + CSS'}
      </Btn>
      {computed && (<>
        <div style={{display:'flex',gap:6,margin:'6px 0 8px'}}>
          {[
            ['canvas',`${CW}×${CH}`],
            ['strokes',String(strokes.length)],
            ['duration',`${computed.totalDur}s`],
          ].map(([k,v])=>(
            <div key={k} style={{flex:1,padding:'5px 6px',background:C.code,borderRadius:3,textAlign:'center'}}>
              <div style={{fontSize:7,color:C.dim,letterSpacing:'0.1em',textTransform:'uppercase',marginBottom:2}}>{k}</div>
              <div style={{fontSize:10,color:C.text,fontFamily:MONO,fontWeight:700}}>{v}</div>
            </div>
          ))}
        </div>
        <textarea readOnly value={svgCode} onClick={e=>{e.target.select();doCopy();}}
          style={{
            width:'100%', padding:'8px 10px', background:C.code,
            border:`1px solid ${C.border}`, borderRadius:2,
            fontSize:8, color:C.sub, fontFamily:MONO,
            resize:'none', height:100, lineHeight:1.6, cursor:'pointer', outline:'none',
          }}/>
        <div style={{fontSize:8,color:C.dim,marginTop:3}}>click to select · ⌘C to copy</div>
      </>)}
      {!computed && (
        <div style={{fontSize:9,color:C.dim,lineHeight:2.2}}>
          <div style={{color:C.text,fontWeight:700,marginBottom:6,fontSize:10}}>how to use</div>
          <div>① pick a canvas ratio</div>
          <div>② upload a reference image</div>
          <div>③ adjust opacity + position</div>
          <div>④ switch to draw — trace away</div>
          <div>⑤ preview the animation</div>
          <div>⑥ copy SVG + CSS</div>
          <div style={{marginTop:10,lineHeight:1.9}}>
            <b>image &amp; guides</b> — never exported<br/>
            <b>scroll</b> — zoom image (pan mode)<br/>
            <b>⌘Z / ⌘⇧Z</b> — undo / redo
          </div>
        </div>
      )}
    </>
  );

  /* ═══════════════════════════════════════════════════════════════
     DESKTOP PANEL
  ═══════════════════════════════════════════════════════════════ */
  const desktopPanel = (
    <div style={{
      width:252, background:C.panelBg, borderLeft:`1px solid ${C.border}`,
      padding:'16px 16px', overflowY:'auto', flexShrink:0, display:'flex', flexDirection:'column',
    }}>
      {setupControls}

      <HR mt={8} mb={12}/>
      <SH label="stroke"/>
      {strokeControls}
      <div style={{display:'flex',gap:5,marginBottom:5}}>
        <Btn onClick={undo} disabled={!undoStack.length} small style={{flex:1}}>↩ undo</Btn>
        <Btn onClick={redo} disabled={!redoStack.length} small style={{flex:1}}>redo ↪</Btn>
      </div>
      <Btn onClick={doErase} disabled={!strokes.length}>erase all</Btn>

      <HR mt={8} mb={12}/>
      <SH label="animation"/>
      {animControls}
      <Btn onClick={()=>{setAnimKey(k=>k+1);setPreviewing(true);}} disabled={!computed} dark>
        ▶  preview
      </Btn>

      <HR mt={8} mb={12}/>
      <SH label="export"/>
      {exportBlock}
    </div>
  );

  /* ═══════════════════════════════════════════════════════════════
     MOBILE PANEL
  ═══════════════════════════════════════════════════════════════ */
  const TABS = [['setup','⊞'],['stroke','✏'],['animate','▶'],['export','⇑']];

  const mobilePanel = (
    <div style={{background:C.panelBg,borderTop:`1px solid ${C.border}`,flexShrink:0}}>
      {/* Action bar */}
      <div style={{display:'flex',gap:5,padding:'9px 12px',borderBottom:`1px solid ${C.border}`,alignItems:'center'}}>
        <Btn onClick={undo} disabled={!undoStack.length} small>↩</Btn>
        <Btn onClick={redo} disabled={!redoStack.length} small>↪</Btn>
        <Btn onClick={doErase} disabled={!strokes.length} small>✕</Btn>
        <Btn onClick={()=>setPanMode(v=>!v)} small active={panMode} style={{minWidth:38}}>✋</Btn>
        <div style={{flex:1}}/>
        <Btn onClick={()=>{setAnimKey(k=>k+1);setPreviewing(true);}} disabled={!computed} dark small>▶</Btn>
        <Btn onClick={doCopy} disabled={!computed} dark={copied} small style={{minWidth:72}}>
          {copied?'✓ Copied':'Copy'}
        </Btn>
      </div>
      {/* Tabs */}
      <div style={{display:'flex',borderBottom:`1px solid ${C.border}`}}>
        {TABS.map(([tab,icon])=>(
          <button key={tab} onClick={()=>setMobileTab(tab)} style={{
            flex:1, padding:'7px 0', fontSize:8,
            background: mobileTab===tab?C.tabActive:'transparent',
            border:'none',
            borderBottom: mobileTab===tab?`2px solid ${C.text}`:'2px solid transparent',
            cursor:'pointer', letterSpacing:'0.08em', textTransform:'uppercase',
            color: mobileTab===tab?C.text:C.dim, fontFamily:MONO,
          }}>{icon} {tab}</button>
        ))}
      </div>
      {/* Tab content */}
      <div style={{overflowY:'auto',maxHeight:240,padding:'12px 14px'}}>
        {mobileTab==='setup'   && setupControls}
        {mobileTab==='stroke'  && (
          <div style={{display:'grid',gridTemplateColumns:'1fr 1fr',gap:'0 18px'}}>
            {strokeControls}
          </div>
        )}
        {mobileTab==='animate' && (
          <div style={{display:'grid',gridTemplateColumns:'1fr 1fr',gap:'0 18px'}}>
            {animControls}
            <div style={{gridColumn:'1/-1'}}>
              <Btn onClick={()=>{setAnimKey(k=>k+1);setPreviewing(true);}} disabled={!computed} dark>
                ▶  preview
              </Btn>
            </div>
          </div>
        )}
        {mobileTab==='export'  && exportBlock}
      </div>
    </div>
  );

  /* ═══════════════════════════════════════════════════════════════
     RENDER
  ═══════════════════════════════════════════════════════════════ */
  return (
    <div ref={containerRef} style={{
      display:'flex', flexDirection:'column', height:'100vh',
      background:C.panelBg, fontFamily:MONO, fontSize:11, color:C.text,
    }}>
      <style>{`
        *{box-sizing:border-box}body{margin:0}
        input[type=range]{-webkit-appearance:none;appearance:none;height:3px;border-radius:2px;
          background:${C.border};outline:none;width:100%}
        input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:14px;height:14px;
          border-radius:50%;background:${C.btnDark};cursor:pointer;
          border:2px solid ${C.panelBg};box-shadow:0 1px 3px rgba(0,0,0,0.22)}
        input[type=range]::-moz-range-thumb{width:14px;height:14px;border-radius:50%;
          background:${C.btnDark};cursor:pointer;border:2px solid ${C.panelBg}}
        button:hover:not(:disabled){opacity:0.75}
        textarea{font-family:${MONO};-webkit-overflow-scrolling:touch}
        @keyframes linea_draw{to{stroke-dashoffset:0}}
      `}</style>

      {/* Header */}
      <div style={{
        display:'flex', alignItems:'center', justifyContent:'space-between',
        padding:`${narrow?9:11}px 18px`,
        borderBottom:`1px solid ${C.border}`, background:C.headerBg, flexShrink:0,
      }}>
        <div style={{display:'flex',alignItems:'baseline',gap:10}}>
          <span style={{fontSize:narrow?12:15,fontWeight:700,letterSpacing:'0.04em',color:C.text}}>Linea</span>
          {!narrow && <span style={{fontSize:10,color:C.dim}}>SVG illustration tool</span>}
        </div>
        <div style={{display:'flex',alignItems:'center',gap:12}}>
          {panMode && !narrow && (
            <span style={{
              fontSize:9,color:'#fff',background:C.panBadge,
              padding:'3px 10px',borderRadius:12,letterSpacing:'0.06em',
            }}>✋ PAN MODE</span>
          )}
          {computed && (
            <span style={{fontSize:9,color:C.dim,letterSpacing:'0.08em'}}>
              {strokes.length} stroke{strokes.length!==1?'s':''} · {computed.totalDur}s
            </span>
          )}
        </div>
      </div>

      {/* Body */}
      <div style={{display:'flex',flex:1,flexDirection:narrow?'column':'row',overflow:'hidden',minHeight:0}}>
        {canvasEl}
        {narrow ? mobilePanel : desktopPanel}
      </div>

      {/* Code modal — clipboard last resort */}
      {showModal && (
        <div style={{
          position:'fixed',inset:0,background:'rgba(0,0,0,0.6)',zIndex:999,
          display:'flex',alignItems:'center',justifyContent:'center',padding:20,
        }} onClick={()=>setShowModal(false)}>
          <div style={{
            background:C.panelBg,border:`1px solid ${C.border}`,borderRadius:4,
            padding:20,width:'100%',maxWidth:560,
          }} onClick={e=>e.stopPropagation()}>
            <div style={{display:'flex',justifyContent:'space-between',alignItems:'center',marginBottom:12}}>
              <span style={{fontSize:11,fontWeight:700,color:C.text,fontFamily:MONO}}>
                SELECT ALL &amp; COPY  (⌘A then ⌘C)
              </span>
              <button onClick={()=>setShowModal(false)}
                style={{background:'none',border:'none',cursor:'pointer',fontSize:18,color:C.dim,lineHeight:1}}>✕</button>
            </div>
            <textarea readOnly value={svgCode}
              onFocus={e=>e.target.select()} onClick={e=>e.target.select()}
              style={{
                width:'100%',height:280,padding:'10px 12px',
                background:C.code,border:`1px solid ${C.border}`,borderRadius:2,
                fontSize:9,color:C.sub,fontFamily:MONO,lineHeight:1.6,resize:'none',outline:'none',
              }}/>
          </div>
        </div>
      )}
    </div>
  );
}
