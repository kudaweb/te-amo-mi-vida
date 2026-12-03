(() => {
  'use strict';

  const INTRO_DURATION_MS = 3000;
  const ROSES_RAMP = ' .:-=+*#%@';
  const ENVELOPE_RAMP = ' .,:;-=+*#%@';
  const LUM_THRESHOLD = 20;
  const SLOWDOWN_WINDOW_SEC = 1.6;
  const CROSSFADE_WINDOW_SEC = 0.85;
  const MIN_PLAYBACK_RATE = 0.5;
  const MORPH_DURATION_MS = 1150;
  const REVERSE_MORPH_MS = 980;
  const HEART_MORPH_DURATION_MS = 1650;

  // Hora oficial de Caracas (UTC-4 fijo, sin horario de verano)
  const CARACAS_OFFSET_MS = -4 * 3600 * 1000;
  const LOVE_START_UTC_MS = Date.UTC(2026, 4, 20, 16, 36, 0); // 20 de mayo de 2026, 12:36 hora Caracas
  const UNLOCK_DEC20_UTC_MS = Date.UTC(2026, 11, 20, 4, 0, 0); // 20 de diciembre de 2026, 00:00 hora Caracas

  const IS_MOBILE_UA = /Android|iPhone|iPad|iPod|Mobile/i.test(navigator.userAgent || '');
  const IS_MOBILE_VIEW =
    Math.min(window.innerWidth, window.innerHeight) < 520 ||
    (('ontouchstart' in window || navigator.maxTouchPoints > 0) && Math.min(window.innerWidth, window.innerHeight) < 900);
  const IS_MOBILE_MEDIA = IS_MOBILE_VIEW || IS_MOBILE_UA;
  const ENVELOPE_CROP = IS_MOBILE_VIEW
    ? { x: 0.325, y: 0.095, w: 0.35, h: 0.70 }
    : { x: 0.30, y: 0.09, w: 0.40, h: 0.73 };
  const HEART_CROP = { x: 0.15, y: 0.05, w: 0.36, h: 0.88 };
  const BOUQUET_CROP = { x: 0.225, y: 0.050, w: 0.540, h: 0.900 };
  const PANDA_CROP = { x: 0.140, y: 0.095, w: 0.720, h: 0.820 };
  const PIECE_ALPHA_CROP = { x: 0.390, y: 0.205, w: 0.220, h: 0.386 };
  const OUTLINE_ALPHA_CROP = { x: 0.372, y: 0.296, w: 0.256, h: 0.418 };
  const FULL_CROP = { x: 0, y: 0, w: 1, h: 1 };

  const SCRUB_FRAME_COUNT = IS_MOBILE_MEDIA ? 42 : 72;
  const SCRUB_TEX_W = IS_MOBILE_MEDIA ? 144 : 200;
  const SCRUB_TEX_H = IS_MOBILE_MEDIA ? 146 : 202;

  const loadFill = document.getElementById('load-fill');
  const stage = document.getElementById('stage');
  const introOverlay = document.getElementById('intro-overlay');
  const video = document.getElementById('source-video');
  const loopVideo = document.getElementById('loop-video');
  const envelopeOpenVideo = document.getElementById('envelope-open-video');
  const envelopeSlideVideo = document.getElementById('envelope-slide-video');
  const heartVideo = document.getElementById('heart-video');
  const bouquetVideo = document.getElementById('bouquet-video');
  const pandaVideo = document.getElementById('panda-video');
  const canvas = document.getElementById('ascii-canvas');
  const ctx = canvas.getContext('2d', IS_MOBILE_VIEW ? { alpha: false } : { alpha: false, desynchronized: true });
  const enterWrap = document.getElementById('enter-wrap');
  const enterBtn = document.getElementById('enter-btn');
  const backBtn = document.getElementById('back-btn');
  const actionPrompt = document.getElementById('action-prompt');
  const dedicationPanel = document.getElementById('dedication-panel');
  const dedicationLines = Array.from(document.querySelectorAll('.dedication-line'));

  const offscreen = document.createElement('canvas');
  const offCtx = offscreen.getContext('2d', { willReadFrequently: true });

  const FONT_FAMILY = 'ui-monospace, "SF Mono", Menlo, Monaco, Consolas, "Liberation Mono", monospace';

  // LUT 6-bit por canal para renderizado estático/video
  const COLOR_LUT = new Array(262144);
  // LUT 5-bit + cubetas para ordenar partículas por color
  const COLOR_LUT_5 = new Array(32768);
  const morphBucketHead = new Int32Array(32768).fill(-1);
  let morphNext = new Int32Array(0);
  let morphActiveBuckets = new Int32Array(0);
  let morphX = new Int16Array(0);
  let morphY = new Int16Array(0);
  let morphCh = [];
  let morphFadeIdx = new Int32Array(0);
  let morphFadeAlpha = new Float32Array(0);

  function getCachedRgb(r, g, b) {
    const rq = r >> 2;
    const gq = g >> 2;
    const bq = b >> 2;
    const key = (rq << 12) | (gq << 6) | bq;
    let str = COLOR_LUT[key];
    if (str === undefined) {
      const rr = Math.min(255, (rq << 2) + 2);
      const gg = Math.min(255, (gq << 2) + 2);
      const bb = Math.min(255, (bq << 2) + 2);
      str = `rgb(${rr},${gg},${bb})`;
      COLOR_LUT[key] = str;
    }
    return str;
  }

  function getColorKey(r, g, b) {
    return ((r >> 2) << 12) | ((g >> 2) << 6) | (b >> 2);
  }

  function getCachedRgb5(r, g, b) {
    const rq = r >> 3;
    const gq = g >> 3;
    const bq = b >> 3;
    const key = (rq << 10) | (gq << 5) | bq;
    if (COLOR_LUT_5[key] === undefined) {
      const rr = Math.min(255, (rq << 3) + 4);
      const gg = Math.min(255, (gq << 3) + 4);
      const bb = Math.min(255, (bq << 3) + 4);
      COLOR_LUT_5[key] = `rgb(${rr},${gg},${bb})`;
    }
    return key;
  }

  let layout = {
    cols: 0,
    rows: 0,
    cellW: 5,
    cellH: 9,
    fontSize: 9,
    offsetX: 0,
    offsetY: 0,
    dpr: 1,
    viewW: 0,
    viewH: 0,
    mode: 'roses',
    crop: FULL_CROP,
  };

  let lumBuffer = new Float32Array(0);
  let colorR = new Uint8ClampedArray(0);
  let colorG = new Uint8ClampedArray(0);
  let colorB = new Uint8ClampedArray(0);
  let charBuffer = [];

  let envTargetCache = null;

  // Cachés de frames pre-decodificados en Atlas Sprite-Sheet GPU (1 único <canvas> por video -> 0 saturación VRAM/Skia en Android)
  function createFrameCache(durationMs) {
    return {
      atlas: null,
      atlasCols: 0,
      atlasRows: 0,
      texW: 0,
      texH: 0,
      frameCount: 0,
      validMask: null,
      ready: false,
      extracting: false,
      durationMs: durationMs || 0,
      videoWidth: 1920,
      videoHeight: 1080,
    };
  }

  const LOOP_FRAME_COUNT = IS_MOBILE_MEDIA ? 42 : 72;
  const LOOP_TEX_W = IS_MOBILE_MEDIA ? 160 : 240;
  const LOOP_TEX_H = IS_MOBILE_MEDIA ? 90 : 135;
  const loopFrameCache = createFrameCache(5950);
  let loopStartWallMs = 0;

  const HEART_FRAME_COUNT = IS_MOBILE_MEDIA ? 36 : 72;
  const heartFrameCache = createFrameCache(5950);
  let heartStartWallMs = 0;

  const BOUQUET_FRAME_COUNT = IS_MOBILE_MEDIA ? 36 : 72;
  const bouquetFrameCache = createFrameCache(4950);
  let bouquetStartWallMs = 0;

  const PANDA_FRAME_COUNT = IS_MOBILE_MEDIA ? 36 : 72;
  const pandaFrameCache = createFrameCache(4950);
  let pandaStartWallMs = 0;

  const frameCaches = {
    open: createFrameCache(3000),
    slide: createFrameCache(3000),
  };

  const warmedFontKeys = new Set();
  function warmFontRange(minFs, maxFs, chars) {
    const sample = chars || ' .,:;-=+*#%@/|\\';
    const step = IS_MOBILE_VIEW ? 1 : 0.5;
    for (let fs = minFs; fs <= maxFs + 0.01; fs += step) {
      const k = `${fs.toFixed(1)}|${sample.length}`;
      if (warmedFontKeys.has(k)) continue;
      warmedFontKeys.add(k);
      ctx.font = `600 ${fs}px ${FONT_FAMILY}`;
      ctx.fillText(sample, -200, -200);
    }
  }

  function quantizeMorphFontSize(rawFontSize) {
    return IS_MOBILE_VIEW ? Math.round(rawFontSize) : Math.round(rawFontSize * 2) * 0.5;
  }

  function prewarmAllLayoutFonts() {
    const viewW = stage.clientWidth || Math.max(window.innerWidth, window.innerHeight) || 851;
    const viewH = stage.clientHeight || Math.min(window.innerWidth, window.innerHeight) || 393;
    const modes = ['roses', 'envelope', 'puzzle', 'heart', 'bouquet', 'panda', 'counter'];
    for (let i = 0; i < modes.length; i++) {
      const cfg = getLayoutConfigForMode(modes[i], viewW, viewH);
      const fs = Math.round(cfg.fontSize * 10) / 10;
      const qFs = quantizeMorphFontSize(fs);
      warmFontRange(qFs, qFs, ' .,:;-=+*#%@/|\\0123456789:');
    }
  }

  function resetMorphBuckets() {
    morphBucketHead.fill(-1);
  }

  function flushMorphBuckets(count, activeBucketCount, fadeCount) {
    ctx.globalAlpha = 1;
    for (let bIdx = 0; bIdx < activeBucketCount; bIdx++) {
      const key = morphActiveBuckets[bIdx];
      ctx.fillStyle = COLOR_LUT_5[key];
      let pIdx = morphBucketHead[key];
      morphBucketHead[key] = -1;
      let guard = count + 1;
      while (pIdx !== -1 && guard-- > 0) {
        ctx.fillText(morphCh[pIdx], morphX[pIdx], morphY[pIdx]);
        pIdx = morphNext[pIdx];
      }
    }

    if (fadeCount > 0) {
      let lastA = -1;
      let lastK = -1;
      for (let f = 0; f < fadeCount; f++) {
        const idx = morphFadeIdx[f];
        const a = morphFadeAlpha[f];
        const k = morphNext[idx];
        if (a !== lastA) {
          ctx.globalAlpha = a;
          lastA = a;
        }
        if (k !== lastK) {
          ctx.fillStyle = COLOR_LUT_5[k];
          lastK = k;
        }
        ctx.fillText(morphCh[idx], morphX[idx], morphY[idx]);
      }
      ctx.globalAlpha = 1;
    }
  }

  const heartPieceImg = new Image();
  const heartOutlineImg = new Image();
  let heartPieceReady = false;
  let heartOutlineReady = false;
  let outlineBoostCanvas = null;
  const outlineWorkCanvas = document.createElement('canvas');
  const outlineWorkCtx = outlineWorkCanvas.getContext('2d', { willReadFrequently: true });

  function buildOutlineBoostCanvas() {
    if (!heartOutlineReady || !heartOutlineImg.naturalWidth) return null;
    const nw = heartOutlineImg.naturalWidth;
    const nh = heartOutlineImg.naturalHeight;
    const sx = OUTLINE_ALPHA_CROP.x * nw;
    const sy = OUTLINE_ALPHA_CROP.y * nh;
    const sw = OUTLINE_ALPHA_CROP.w * nw;
    const sh = OUTLINE_ALPHA_CROP.h * nh;

    const cw = 264;
    const ch = Math.max(160, Math.round((sh / sw) * cw));
    const c = document.createElement('canvas');
    c.width = cw;
    c.height = ch;
    const cctx = c.getContext('2d', { willReadFrequently: true });
    cctx.clearRect(0, 0, cw, ch);

    const offsets = [
      [0, 0],
      [-1.3, 0],
      [1.3, 0],
      [0, -1.3],
      [0, 1.3],
      [-0.95, -0.95],
      [0.95, -0.95],
      [-0.95, 0.95],
      [0.95, 0.95],
    ];
    for (let i = 0; i < offsets.length; i++) {
      cctx.drawImage(heartOutlineImg, sx, sy, sw, sh, offsets[i][0], offsets[i][1], cw, ch);
    }
    return c;
  }

  function loadImageAsset(img, src, timeoutMs) {
    return new Promise((resolve) => {
      let settled = false;
      let timer = null;
      const done = (ok) => {
        if (settled) return;
        settled = true;
        window.clearTimeout(timer);
        resolve(ok);
      };
      timer = window.setTimeout(() => done(false), timeoutMs || 8000);
      img.addEventListener('load', () => done(true), { once: true });
      img.addEventListener('error', () => done(false), { once: true });
      img.src = src;
      if (img.complete && img.naturalWidth > 0) done(true);
    });
  }

  const DIRECT_VIDEO_URL_MAP = {
    'video.mp4': 'video.mp4?v=3',
    'roses-loop.mp4': 'roses-loop.mp4?v=3',
    'envelope-open.mp4': 'envelope-open.mp4?v=3',
    'envelope-slide.mp4': 'envelope-slide.mp4?v=3',
    'heart-loop.mp4': 'heart-loop.mp4?v=3',
    'bouquet-loop.mp4': 'bouquet-loop.mp4?v=3',
    'panda-loop.mp4': 'panda-loop.mp4?v=3',
  };

  const blobSrcMap = {
    'video.mp4': 'video.mp4?v=3',
    'roses-loop.mp4': 'roses-loop.mp4?v=3',
    'envelope-open.mp4': 'envelope-open.mp4?v=3',
    'envelope-slide.mp4': 'envelope-slide.mp4?v=3',
    'heart-loop.mp4': 'heart-loop.mp4?v=3',
    'bouquet-loop.mp4': 'bouquet-loop.mp4?v=3',
    'panda-loop.mp4': 'panda-loop.mp4?v=3',
  };

  function sleepMs(ms) {
    return new Promise((resolve) => window.setTimeout(resolve, ms));
  }

  function revokeBlobFor(name) {
    const url = blobSrcMap[name];
    if (typeof url === 'string' && url.startsWith('blob:')) {
      try {
        URL.revokeObjectURL(url);
      } catch (_) {}
    }
    delete blobSrcMap[name];
  }

  // Estado GSAP de interacción 3D / scrubbing
  const gsapApi = window.gsap || null;
  const scrubState = { progress: 0 };
  let activeScrubType = 'open'; // 'open' | 'slide'
  let isAnimatingScrub = false;
  let lastScrubDrawKey = '';

  const tiltXTo = gsapApi ? gsapApi.quickTo(canvas, 'rotationX', { duration: 0.24, ease: 'power2.out' }) : null;
  const tiltYTo = gsapApi ? gsapApi.quickTo(canvas, 'rotationY', { duration: 0.24, ease: 'power2.out' }) : null;
  const scaleTo = gsapApi ? gsapApi.quickTo(canvas, 'scale', { duration: 0.28, ease: 'power2.out' }) : null;
  const liftYTo = gsapApi ? gsapApi.quickTo(canvas, 'y', { duration: 0.24, ease: 'power2.out' }) : null;

  let dragActive = false;
  let dragPointerId = null;
  let dragStartX = 0;
  let dragStartY = 0;
  let dragStartProgress = 0;
  let dragTargetProgress = 0;
  let dragDirectionSign = 0; // -1 (arriba), +1 (abajo), 0 (sin decidir aún)
  let dragSamples = [];
  let wheelIdleTimer = null;
  let scrubUnlockAtMs = 0;

  // Partículas para reordenamiento bidireccional continuo (rosas <-> carta y rompecabezas -> corazón)
  let morphParticles = [];
  let morphStartMs = 0;
  let morphDurationMs = MORPH_DURATION_MS;
  let morphDirection = 'to_envelope';
  let morphPrepared = false;
  let morphStartFontSize = 9;
  let morphEndFontSize = 7;
  let morphRosesLayout = null;
  let morphRoseLum = new Float32Array(0);
  let morphRoseR = new Uint8ClampedArray(0);
  let morphRoseG = new Uint8ClampedArray(0);
  let morphRoseB = new Uint8ClampedArray(0);
  let morphRoseChars = [];
  let lastMorphRoseKey = '';

  let morphHeartLayout = null;
  let morphHeartLum = new Float32Array(0);
  let morphHeartR = new Uint8ClampedArray(0);
  let morphHeartG = new Uint8ClampedArray(0);
  let morphHeartB = new Uint8ClampedArray(0);
  let morphHeartChars = [];
  let lastMorphHeartKey = '';
  let heartMorphPivotX = 0;
  let heartMorphPivotY = 0;
  let heartMorphMaxDist = 1;
  const HEART_ALCHEMY_GLYPHS = '*+#@=:.-';

  let morphBouquetLayout = null;
  let morphBouquetLum = new Float32Array(0);
  let morphBouquetR = new Uint8ClampedArray(0);
  let morphBouquetG = new Uint8ClampedArray(0);
  let morphBouquetB = new Uint8ClampedArray(0);
  let morphBouquetChars = [];
  let lastMorphBouquetKey = '';

  let morphPandaLayout = null;
  let morphPandaLum = new Float32Array(0);
  let morphPandaR = new Uint8ClampedArray(0);
  let morphPandaG = new Uint8ClampedArray(0);
  let morphPandaB = new Uint8ClampedArray(0);
  let morphPandaChars = [];
  let lastMorphPandaKey = '';

  const counterSrcCanvas = document.createElement('canvas');
  const counterSrcCtx = counterSrcCanvas.getContext('2d', { alpha: false, willReadFrequently: true });
  let morphCounterLayout = null;
  let morphCounterLum = new Float32Array(0);
  let morphCounterR = new Uint8ClampedArray(0);
  let morphCounterG = new Uint8ClampedArray(0);
  let morphCounterB = new Uint8ClampedArray(0);
  let morphCounterChars = [];
  let lastMorphCounterSec = -1;
  let counterHintTimer = null;
  let counterMilestoneOpen = false;
  const bloomSwipe = { active: false, pointerId: null, startX: 0, startY: 0 };

  let lastRenderKey = '';

  // Estados:
  // 'intro' | 'bloom_ready' | 'bloom' | 'loop' | 'morphing' |
  // 'envelope_ready' | 'envelope_opened_ready' | 'heart_puzzle' | 'heart_morphing' | 'heart_scene' | 'bouquet_morphing' | 'bouquet_scene' | 'panda_morphing' | 'panda_scene' | 'counter_morphing' | 'counter_scene'
  let phase = 'intro';
  let rafId = null;
  let needsStaticRedraw = false;

  let transitionStarted = false;
  let transitionStartWallMs = 0;
  let crossfadeStarted = false;
  let crossfadeStartWallMs = 0;
  let buttonShown = false;

  function clamp01(v) {
    return v < 0 ? 0 : v > 1 ? 1 : v;
  }

  function smoothstep(edge0, edge1, x) {
    const t = clamp01((x - edge0) / (edge1 - edge0));
    return t * t * (3 - 2 * t);
  }

  function easeInOutCubic(t) {
    return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) * 0.5;
  }

  function lerp(a, b, t) {
    return a + (b - a) * t;
  }

  function hash2D(x, y) {
    const s = Math.sin(x * 127.1 + y * 311.7) * 43758.5453123;
    return s - Math.floor(s);
  }

  function isEnvelopePhase(p) {
    return p === 'envelope_ready' || p === 'envelope_opened_ready';
  }

  function isScrubbablePhase(p) {
    return p === 'envelope_ready' || p === 'envelope_opened_ready';
  }

  function getLayoutConfigForMode(mode, viewW, viewH) {
    const minDim = Math.min(viewW, viewH);
    if (mode === 'counter') {
      const fontSize = IS_MOBILE_VIEW
        ? Math.max(4.6, Math.min(6.4, minDim / 78))
        : Math.max(6.6, Math.min(9.8, minDim / 96));
      return {
        mode: 'counter',
        fontSize,
        crop: FULL_CROP,
        edgeThreshold: 28,
        satBoost: 1.35,
        gain: 1.12,
        ramp: ENVELOPE_RAMP,
        topBias: 0.5,
        fillFactor: 0.9,
        leftHalf: true,
        counterGrid: true,
      };
    }
    if (mode === 'heart' || mode === 'bouquet' || mode === 'panda') {
      const fontSize = IS_MOBILE_VIEW
        ? Math.max(5.0, Math.min(7.5, minDim / 68))
        : Math.max(6.8, Math.min(11.0, minDim / 84));
      return {
        mode,
        fontSize,
        crop: mode === 'panda' ? PANDA_CROP : mode === 'bouquet' ? BOUQUET_CROP : HEART_CROP,
        edgeThreshold: 32,
        satBoost: 1.4,
        gain: 1.15,
        ramp: ENVELOPE_RAMP,
        topBias: 0.5,
        fillFactor: 0.92,
        leftHalf: true,
      };
    }
    if (mode === 'envelope' || mode === 'puzzle') {
      const fontSize = IS_MOBILE_VIEW
        ? Math.max(4.4, Math.min(6.0, minDim / 84))
        : Math.max(5.8, Math.min(11.5, minDim / 102));
      return {
        mode,
        fontSize,
        crop: ENVELOPE_CROP,
        edgeThreshold: IS_MOBILE_VIEW ? 22 : 26,
        satBoost: 1.52,
        gain: 1.09,
        ramp: ENVELOPE_RAMP,
        topBias: mode === 'puzzle' ? 0.5 : 0.44,
        fillFactor: mode === 'puzzle' ? 1.0 : (IS_MOBILE_VIEW ? 1.04 : 0.94),
        fullScreenGrid: mode === 'puzzle',
      };
    }
    const fontSize = Math.max(7.2, Math.min(16, minDim / 74));
    return {
      mode: 'roses',
      fontSize,
      crop: FULL_CROP,
      edgeThreshold: 44,
      satBoost: 1.28,
      gain: 1.14,
      ramp: ROSES_RAMP,
      topBias: 0.5,
      fillFactor: 1.0,
    };
  }

  function getActiveMediaForLayout(mode) {
    if (mode === 'panda') {
      if (pandaVideo.videoWidth) return pandaVideo;
      return pandaFrameCache.videoWidth ? pandaFrameCache : video;
    }
    if (mode === 'bouquet') {
      if (bouquetVideo.videoWidth) return bouquetVideo;
      return bouquetFrameCache.videoWidth ? bouquetFrameCache : video;
    }
    if (mode === 'heart') {
      if (heartVideo.videoWidth) return heartVideo;
      return heartFrameCache.videoWidth ? heartFrameCache : video;
    }
    if (mode === 'envelope' || mode === 'puzzle') {
      if (phase === 'envelope_opened_ready' || phase === 'heart_puzzle') {
        if (envelopeSlideVideo.videoWidth) return envelopeSlideVideo;
        return frameCaches.slide.videoWidth ? frameCaches.slide : frameCaches.open;
      }
      if (envelopeOpenVideo.videoWidth) return envelopeOpenVideo;
      return frameCaches.open.videoWidth ? frameCaches.open : frameCaches.slide;
    }
    if (phase === 'loop') {
      if (loopVideo.videoWidth) return loopVideo;
      if (loopFrameCache.videoWidth) return loopFrameCache;
    }
    return video.videoWidth ? video : loopFrameCache;
  }

  function getOptimalDpr(viewW, viewH) {
    const rawDpr = window.devicePixelRatio || 1;
    const area = Math.max(1, viewW * viewH);
    const maxBudgetPixels = IS_MOBILE_VIEW ? 1250000 : 2200000;
    const maxDpr = IS_MOBILE_VIEW ? 1.75 : 2;
    const budgetDpr = Math.sqrt(maxBudgetPixels / area);
    return Math.max(1, Math.min(maxDpr, rawDpr, budgetDpr));
  }

  function isPortraitRotated() {
    if (window.matchMedia) {
      return window.matchMedia('(orientation: portrait)').matches;
    }
    return window.innerHeight > window.innerWidth;
  }

  function getStageCoords(e) {
    // Coordenadas relativas a .stage usando getBoundingClientRect (soporte seguro para barras móviles/Android)
    const rect = stage.getBoundingClientRect();
    if (isPortraitRotated()) {
      return {
        x: e.clientY - rect.top,
        y: rect.right - e.clientX,
      };
    }
    return {
      x: e.clientX - rect.left,
      y: e.clientY - rect.top,
    };
  }

  function buildLayoutForMode(mode) {
    const isPortraitViewport = isPortraitRotated();
    const viewW = stage.clientWidth || (isPortraitViewport ? window.innerHeight : window.innerWidth);
    const viewH = stage.clientHeight || (isPortraitViewport ? window.innerWidth : window.innerHeight);
    const dpr = getOptimalDpr(viewW, viewH);

    const targetW = Math.max(1, Math.floor(viewW * dpr));
    const targetH = Math.max(1, Math.floor(viewH * dpr));
    if (canvas.width !== targetW || canvas.height !== targetH) {
      canvas.width = targetW;
      canvas.height = targetH;
    }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    const cfg = getLayoutConfigForMode(mode, viewW, viewH);
    const fontSize = Math.round(cfg.fontSize * 10) / 10;
    ctx.font = `600 ${fontSize}px ${FONT_FAMILY}`;
    const cellW = ctx.measureText('M').width || fontSize * 0.6;
    const cellH = fontSize * 1.08;

    const availW = cfg.leftHalf
      ? mode === 'counter'
        ? viewW * (IS_MOBILE_VIEW ? 0.46 : 0.47)
        : (mode === 'bouquet' || mode === 'panda')
          ? viewW * (IS_MOBILE_VIEW ? 0.44 : 0.46)
          : viewW * 0.52
      : viewW * cfg.fillFactor;
    const availH = viewH * cfg.fillFactor;
    let cols;
    let rows;

    if (cfg.fullScreenGrid) {
      cols = Math.max(20, Math.floor(viewW / cellW));
      rows = Math.max(16, Math.floor(viewH / cellH));
    } else if (cfg.counterGrid) {
      cols = Math.max(48, Math.floor(availW / cellW));
      rows = Math.max(28, Math.floor(availH / cellH));
    } else {
      const ref = getActiveMediaForLayout(mode);
      const vw = ref.videoWidth || 16;
      const vh = ref.videoHeight || 9;
      const cropAspect = (vw * cfg.crop.w) / (vh * cfg.crop.h);
      const availAspect = availW / availH;

      let drawW;
      let drawH;
      if (availAspect > cropAspect) {
        drawH = availH;
        drawW = drawH * cropAspect;
      } else {
        drawW = availW;
        drawH = drawW / cropAspect;
      }

      cols = Math.max(20, Math.floor(drawW / cellW));
      rows = Math.max(16, Math.floor(drawH / cellH));
    }

    const actualW = cols * cellW;
    const actualH = rows * cellH;
    const offsetX = cfg.leftHalf
      ? (mode === 'bouquet' || mode === 'panda' || mode === 'counter')
        ? viewW * (IS_MOBILE_VIEW ? 0.02 : 0.03) + (availW - actualW) * 0.5
        : viewW * 0.03 + (availW - actualW) * 0.5
      : (viewW - actualW) * 0.5;
    const offsetY = (viewH - actualH) * cfg.topBias;

    return {
      cols,
      rows,
      cellW,
      cellH,
      fontSize,
      offsetX,
      offsetY,
      dpr,
      viewW,
      viewH,
      mode,
      crop: cfg.crop,
      edgeThreshold: cfg.edgeThreshold,
      satBoost: cfg.satBoost,
      gain: cfg.gain,
      ramp: cfg.ramp,
    };
  }

  function applyLayout(nextLayout) {
    layout = nextLayout;
    offscreen.width = layout.cols;
    offscreen.height = layout.rows;

    const total = layout.cols * layout.rows;
    if (lumBuffer.length !== total) {
      lumBuffer = new Float32Array(total);
      colorR = new Uint8ClampedArray(total);
      colorG = new Uint8ClampedArray(total);
      colorB = new Uint8ClampedArray(total);
      charBuffer = new Array(total).fill(' ');
    }
    clearActiveRunsCache();
    lastRenderKey = '';
    lastScrubDrawKey = '';
  }

  function updateLayout(forceMode) {
    const targetMode =
      forceMode ||
      (phase === 'counter_scene' || phase === 'counter_morphing'
        ? 'counter'
        : phase === 'panda_scene' || phase === 'panda_morphing'
          ? 'panda'
          : phase === 'bouquet_scene' || phase === 'bouquet_morphing'
            ? 'bouquet'
            : phase === 'heart_scene' || phase === 'heart_morphing'
              ? 'heart'
              : phase === 'heart_puzzle'
                ? 'puzzle'
                : isEnvelopePhase(phase)
                  ? 'envelope'
                  : 'roses');
    applyLayout(buildLayoutForMode(targetMode));
    envTargetCache = null;
  }

  function getDirectionalChar(gx, gy) {
    const absX = Math.abs(gx);
    const absY = Math.abs(gy);
    if (absX > absY * 2.1) return '|';
    if (absY > absX * 2.1) return '-';
    return gx * gy > 0 ? '/' : '\\';
  }

  function drawCroppedVideo(targetCtx, mediaEl, cols, rows, crop, alpha) {
    if (!mediaEl || mediaEl.readyState < 2) return;
    const vw = mediaEl.videoWidth || 16;
    const vh = mediaEl.videoHeight || 9;
    targetCtx.save();
    targetCtx.globalAlpha = alpha;
    targetCtx.drawImage(mediaEl, crop.x * vw, crop.y * vh, crop.w * vw, crop.h * vh, 0, 0, cols, rows);
    targetCtx.restore();
  }

  function computeAsciiFromOffscreen(targetLayout, outLum, outR, outG, outB, outChars) {
    const { cols, rows, edgeThreshold, satBoost, gain, ramp } = targetLayout;
    const data = offCtx.getImageData(0, 0, cols, rows).data;
    const total = cols * rows;
    const isEnvelope = targetLayout.mode === 'envelope' || targetLayout.mode === 'puzzle';

    for (let i = 0; i < total; i++) {
      const p = i * 4;
      const r = data[p];
      const g = data[p + 1];
      const b = data[p + 2];

      const recLum = 0.2126 * r + 0.7152 * g + 0.0722 * b;
      const maxCh = r > g ? (r > b ? r : b) : (g > b ? g : b);
      outLum[i] = recLum > maxCh * 0.58 ? recLum : maxCh * 0.58;

      const minCh = r < g ? (r < b ? r : b) : (g < b ? g : b);
      const localSat = isEnvelope && maxCh - minCh > 28 ? satBoost * 1.18 : satBoost;
      const avg = (r + g + b) * 0.3333333;

      let nr = (avg + (r - avg) * localSat) * gain;
      let ng = (avg + (g - avg) * localSat) * gain;
      let nb = (avg + (b - avg) * localSat) * gain;

      outR[i] = nr < 0 ? 0 : nr > 255 ? 255 : nr | 0;
      outG[i] = ng < 0 ? 0 : ng > 255 ? 255 : ng | 0;
      outB[i] = nb < 0 ? 0 : nb > 255 ? 255 : nb | 0;
    }

    const rampLen = ramp.length - 1;
    const invSpan = 1 / (255 - LUM_THRESHOLD);
    const edgeSq = edgeThreshold * edgeThreshold;

    for (let y = 0; y < rows; y++) {
      const rowOffset = y * cols;
      const yUp = y > 0 ? y - 1 : y;
      const yDown = y < rows - 1 ? y + 1 : y;

      for (let x = 0; x < cols; x++) {
        const idx = rowOffset + x;
        const lum = outLum[idx];

        if (lum < LUM_THRESHOLD) {
          outChars[idx] = ' ';
          continue;
        }

        if (x > 0 && x < cols - 1 && y > 0 && y < rows - 1) {
          const gx = outLum[rowOffset + x + 1] - outLum[rowOffset + x - 1];
          const gy = outLum[yDown * cols + x] - outLum[yUp * cols + x];
          if (gx * gx + gy * gy > edgeSq) {
            outChars[idx] = getDirectionalChar(gx, gy);
            continue;
          }
        }

        const norm = (lum - LUM_THRESHOLD) * invSpan;
        outChars[idx] = ramp[Math.round((norm > 1 ? 1 : norm) * rampLen)];
      }
    }
  }

  // Caché de corridas ASCII ya fusionadas para la escena activa (0 getImageData / 0 Sobel tras el 1er ciclo)
  let activeRunsCacheScope = '';
  const activeRunsCache = new Map();

  function clearActiveRunsCache() {
    activeRunsCacheScope = '';
    activeRunsCache.clear();
  }

  function ensureRunsScope(scopeKey) {
    if (activeRunsCacheScope !== scopeKey) {
      activeRunsCache.clear();
      activeRunsCacheScope = scopeKey;
    }
  }

  function buildAsciiRuns(targetLayout, bufR, bufG, bufB, bufChars) {
    const { cols, rows, cellW, cellH, offsetX, offsetY } = targetLayout;
    const RUN_TOLERANCE = targetLayout.mode === 'roses' || targetLayout.mode === 'bouquet' ? 16 : 10;
    const runs = [];

    for (let y = 0; y < rows; y++) {
      const rowOffset = y * cols;
      const py = (offsetY + y * cellH) | 0;

      let runStart = -1;
      let runKey = -1;
      let runR = 0;
      let runG = 0;
      let runB = 0;
      let runStr = '';

      for (let x = 0; x < cols; x++) {
        const idx = rowOffset + x;
        const ch = bufChars[idx];

        if (ch === ' ') {
          if (runStr !== '') {
            runs.push(runKey, (offsetX + runStart * cellW) | 0, py, runStr);
            runStr = '';
          }
          continue;
        }

        const r = bufR[idx];
        const g = bufG[idx];
        const b = bufB[idx];

        if (runStr !== '') {
          const dr = r - runR;
          const dg = g - runG;
          const db = b - runB;
          if (
            dr >= -RUN_TOLERANCE && dr <= RUN_TOLERANCE &&
            dg >= -RUN_TOLERANCE && dg <= RUN_TOLERANCE &&
            db >= -RUN_TOLERANCE && db <= RUN_TOLERANCE
          ) {
            runStr += ch;
            continue;
          }
          runs.push(runKey, (offsetX + runStart * cellW) | 0, py, runStr);
        }

        const key = getColorKey(r, g, b);
        if (COLOR_LUT[key] === undefined) {
          getCachedRgb(r, g, b);
        }
        runStart = x;
        runKey = key;
        runR = r;
        runG = g;
        runB = b;
        runStr = ch;
      }

      if (runStr !== '') {
        runs.push(runKey, (offsetX + runStart * cellW) | 0, py, runStr);
      }
    }
    return runs;
  }

  function drawAsciiRuns(targetLayout, runs) {
    const { fontSize, viewW, viewH } = targetLayout;
    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, viewW, viewH);

    ctx.font = `600 ${fontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    let lastKey = -1;
    for (let i = 0; i < runs.length; i += 4) {
      const key = runs[i];
      if (key !== lastKey) {
        ctx.fillStyle = COLOR_LUT[key];
        lastKey = key;
      }
      ctx.fillText(runs[i + 3], runs[i + 1], runs[i + 2]);
    }
  }

  function drawAsciiBuffers(targetLayout, bufR, bufG, bufB, bufChars, brightness, memoKey) {
    const { cols, rows, cellW, cellH, fontSize, offsetX, offsetY, viewW, viewH } = targetLayout;
    const light = brightness === undefined ? 1 : clamp01(brightness);
    if (light <= 0.008) {
      ctx.fillStyle = '#000000';
      ctx.fillRect(0, 0, viewW, viewH);
      return;
    }

    if (light >= 0.999) {
      const runs = buildAsciiRuns(targetLayout, bufR, bufG, bufB, bufChars);
      if (memoKey !== undefined) {
        activeRunsCache.set(memoKey, runs);
      }
      drawAsciiRuns(targetLayout, runs);
      return;
    }

    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, viewW, viewH);

    ctx.font = `600 ${fontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    let lastKey = -1;
    const RUN_TOLERANCE = targetLayout.mode === 'roses' || targetLayout.mode === 'bouquet' ? 16 : 10;

    for (let y = 0; y < rows; y++) {
      const rowOffset = y * cols;
      const py = (offsetY + y * cellH) | 0;

      let runStart = -1;
      let runKey = -1;
      let runR = 0;
      let runG = 0;
      let runB = 0;
      let runStr = '';

      for (let x = 0; x < cols; x++) {
        const idx = rowOffset + x;
        const ch = bufChars[idx];

        if (ch === ' ') {
          if (runStr !== '') {
            if (runKey !== lastKey) {
              ctx.fillStyle = COLOR_LUT[runKey];
              lastKey = runKey;
            }
            ctx.fillText(runStr, (offsetX + runStart * cellW) | 0, py);
            runStr = '';
          }
          continue;
        }

        const r = (bufR[idx] * light) | 0;
        const g = (bufG[idx] * light) | 0;
        const b = (bufB[idx] * light) | 0;

        if (runStr !== '') {
          const dr = r - runR;
          const dg = g - runG;
          const db = b - runB;
          if (
            dr >= -RUN_TOLERANCE && dr <= RUN_TOLERANCE &&
            dg >= -RUN_TOLERANCE && dg <= RUN_TOLERANCE &&
            db >= -RUN_TOLERANCE && db <= RUN_TOLERANCE
          ) {
            runStr += ch;
            continue;
          }
          if (runKey !== lastKey) {
            ctx.fillStyle = COLOR_LUT[runKey];
            lastKey = runKey;
          }
          ctx.fillText(runStr, (offsetX + runStart * cellW) | 0, py);
        }

        const key = getColorKey(r, g, b);
        if (COLOR_LUT[key] === undefined) {
          getCachedRgb(r, g, b);
        }
        runStart = x;
        runKey = key;
        runR = r;
        runG = g;
        runB = b;
        runStr = ch;
      }

      if (runStr !== '') {
        if (runKey !== lastKey) {
          ctx.fillStyle = COLOR_LUT[runKey];
          lastKey = runKey;
        }
        ctx.fillText(runStr, (offsetX + runStart * cellW) | 0, py);
      }
    }
  }

  function renderMediaAscii(mediaA, mediaB, blendAlpha, force, brightness) {
    const { cols, rows, crop } = layout;
    if (cols === 0 || rows === 0 || !mediaA || mediaA.readyState < 2) return false;

    const light = brightness === undefined ? 1 : clamp01(brightness);
    const keyB = mediaB && blendAlpha > 0 ? `${mediaB.currentTime.toFixed(3)}:${blendAlpha.toFixed(3)}` : '';
    const renderKey = `${layout.mode}|${cols}x${rows}|${mediaA.id}:${mediaA.currentTime.toFixed(3)}|${keyB}|${light.toFixed(3)}`;
    if (!force && renderKey === lastRenderKey) {
      return true;
    }

    try {
      offCtx.clearRect(0, 0, cols, rows);
      if (mediaB && blendAlpha > 0 && mediaB.readyState >= 2) {
        drawCroppedVideo(offCtx, mediaA, cols, rows, crop, 1);
        drawCroppedVideo(offCtx, mediaB, cols, rows, crop, blendAlpha);
      } else {
        drawCroppedVideo(offCtx, mediaA, cols, rows, crop, 1);
      }

      computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
      drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer, light);
      lastRenderKey = renderKey;
      return true;
    } catch (_) {
      return false;
    }
  }

  /* =========================================================
     Extractor en RAM a Atlas Sprite-Sheet GPU (1 <canvas> por video: 0 saturación en Android)
     ========================================================= */
  const blackProbeCanvas = document.createElement('canvas');
  blackProbeCanvas.width = 16;
  blackProbeCanvas.height = 16;
  const blackProbeCtx = blackProbeCanvas.getContext('2d', { willReadFrequently: true });

  function computeAtlasGrid(frameCount, texW, texH) {
    let bestCols = Math.max(1, Math.ceil(Math.sqrt(frameCount)));
    let bestRows = Math.ceil(frameCount / bestCols);
    let bestMaxDim = Math.max(bestCols * texW, bestRows * texH);
    for (let c = 1; c <= frameCount; c++) {
      const r = Math.ceil(frameCount / c);
      const maxDim = Math.max(c * texW, r * texH);
      if (maxDim < bestMaxDim) {
        bestMaxDim = maxDim;
        bestCols = c;
        bestRows = r;
      }
    }
    return { cols: bestCols, rows: bestRows };
  }

  function hasCachedFrames(cache) {
    return !!(cache && cache.atlas && cache.frameCount > 0 && cache.validMask);
  }

  function findNearestValidFrameIndex(cache, targetIdx) {
    if (!hasCachedFrames(cache)) return -1;
    const count = cache.frameCount;
    const clamped = targetIdx < 0 ? 0 : targetIdx >= count ? count - 1 : targetIdx;
    if (cache.validMask[clamped]) return clamped;
    for (let d = 1; d < count; d++) {
      if (clamped - d >= 0 && cache.validMask[clamped - d]) return clamped - d;
      if (clamped + d < count && cache.validMask[clamped + d]) return clamped + d;
    }
    return -1;
  }

  function drawCachedFrame(targetCtx, cache, idx, dx, dy, dw, dh) {
    const useIdx = findNearestValidFrameIndex(cache, idx);
    if (useIdx < 0) return false;
    const sx = (useIdx % cache.atlasCols) * cache.texW;
    const sy = ((useIdx / cache.atlasCols) | 0) * cache.texH;
    targetCtx.drawImage(cache.atlas, sx, sy, cache.texW, cache.texH, dx, dy, dw, dh);
    return true;
  }

  function createHiddenExtractor(srcUrl) {
    const extractor = document.createElement('video');
    extractor.src = srcUrl;
    extractor.muted = true;
    extractor.playsInline = true;
    extractor.setAttribute('playsinline', '');
    extractor.setAttribute('webkit-playsinline', '');
    extractor.preload = 'auto';
    extractor.style.cssText = 'position:fixed;top:0;left:0;width:16px;height:16px;opacity:0.01;pointer-events:none;z-index:-1;';
    (document.body || document.documentElement).appendChild(extractor);
    return extractor;
  }

  function cleanupExtractor(el) {
    if (!el) return;
    try {
      el.pause();
      el.removeAttribute('src');
      el.load();
    } catch (_) {}
    if (el.parentNode) {
      el.parentNode.removeChild(el);
    }
  }

  function releaseVideoElement(mediaEl) {
    if (!mediaEl) return;
    try {
      mediaEl.pause();
      mediaEl.removeAttribute('src');
      delete mediaEl.dataset.fallbackLoading;
      mediaEl.load();
    } catch (_) {}
  }

  function ensureFallbackVideoPlaying(mediaEl, fileKey, resetTime) {
    if (!mediaEl) return;
    try {
      const targetSrc = blobSrcMap[fileKey] || DIRECT_VIDEO_URL_MAP[fileKey] || fileKey;
      if (!mediaEl.getAttribute('src') && targetSrc) {
        mediaEl.src = targetSrc;
        mediaEl.dataset.fallbackLoading = '1';
        mediaEl.load();
      } else if (mediaEl.readyState === 0 && mediaEl.dataset.fallbackLoading !== '1') {
        mediaEl.dataset.fallbackLoading = '1';
        mediaEl.load();
      }
      if (resetTime && mediaEl.readyState >= 1) {
        mediaEl.currentTime = 0;
      }
      mediaEl.loop = true;
      const p = mediaEl.play();
      if (p && typeof p.catch === 'function') p.catch(() => {});
    } catch (_) {}
  }

  function isAtlasTileBlack(cache, idx) {
    try {
      if (!cache || !cache.atlas) return false;
      const sx = (idx % cache.atlasCols) * cache.texW;
      const sy = ((idx / cache.atlasCols) | 0) * cache.texH;
      blackProbeCtx.clearRect(0, 0, 16, 16);
      blackProbeCtx.drawImage(cache.atlas, sx, sy, cache.texW, cache.texH, 0, 0, 16, 16);
      const data = blackProbeCtx.getImageData(0, 0, 16, 16).data;
      let maxRgb = 0;
      for (let i = 0; i < data.length; i += 4) {
        if (data[i] > maxRgb) maxRgb = data[i];
        if (data[i + 1] > maxRgb) maxRgb = data[i + 1];
        if (data[i + 2] > maxRgb) maxRgb = data[i + 2];
        if (maxRgb > 12) return false;
      }
      return maxRgb <= 12;
    } catch (_) {
      return false;
    }
  }

  function extractVideoFramesToCache(cfg) {
    const { srcUrl, fallbackUrl, cache, frameCount, texW, texH, crop, isLoop, defaultDur, storeDuration, onDone, onProgress } = cfg;
    if (!srcUrl || cache.ready) {
      if (onProgress) onProgress(1);
      if (onDone) onDone();
      return;
    }
    if (cache.extracting) return;
    cache.extracting = true;

    const grid = computeAtlasGrid(frameCount, texW, texH);
    const atlas = document.createElement('canvas');
    atlas.width = grid.cols * texW;
    atlas.height = grid.rows * texH;
    // Atlas en memoria CPU (willReadFrequently: true -> 0 MB VRAM GPU y 0 readbacks glReadPixels por frame en móviles)
    const atlasCtx = atlas.getContext('2d', { alpha: false, willReadFrequently: true });
    if (!atlasCtx) {
      cache.extracting = false;
      if (onProgress) onProgress(1);
      if (onDone) onDone();
      return;
    }
    atlasCtx.fillStyle = '#000000';
    atlasCtx.fillRect(0, 0, atlas.width, atlas.height);

    cache.atlas = atlas;
    cache.atlasCols = grid.cols;
    cache.atlasRows = grid.rows;
    cache.texW = texW;
    cache.texH = texH;
    cache.frameCount = frameCount;
    cache.validMask = new Uint8Array(frameCount);

    const extractor = createHiddenExtractor(srcUrl);
    let frameIdx = 0;
    let settled = false;
    let started = false;
    let retriedLoad = false;
    let frame0RafRetried = false;
    let consecutiveSeekTimeouts = 0;
    let checkedSamples = 0;
    let nonBlackSamples = 0;
    let safetyTimer = null;
    let seekWatchdog = null;
    let startFallbackTimer = null;

    function copyTile(srcIdx, dstIdx) {
      const sx = (srcIdx % grid.cols) * texW;
      const sy = ((srcIdx / grid.cols) | 0) * texH;
      const dx = (dstIdx % grid.cols) * texW;
      const dy = ((dstIdx / grid.cols) | 0) * texH;
      atlasCtx.drawImage(atlas, sx, sy, texW, texH, dx, dy, texW, texH);
      cache.validMask[dstIdx] = 1;
    }

    function finish() {
      if (settled) return;
      settled = true;
      window.clearTimeout(safetyTimer);
      window.clearTimeout(seekWatchdog);
      window.clearTimeout(startFallbackTimer);
      if (!cache.ready) {
        let validCount = 0;
        let firstValidIdx = -1;
        for (let i = 0; i < frameCount; i++) {
          if (cache.validMask[i]) {
            validCount++;
            if (firstValidIdx === -1) firstValidIdx = i;
          }
        }
        // Verifica muestra media para evitar marcar como listo un atlas 100% negro de decodificador pausado
        if (validCount >= 1 && nonBlackSamples === 0) {
          const midIdx = Math.min(frameCount - 1, Math.floor(frameCount * 0.5));
          const probeIndices = [firstValidIdx, midIdx, frameCount - 1];
          for (let p = 0; p < probeIndices.length; p++) {
            const pi = probeIndices[p];
            if (pi >= 0 && cache.validMask[pi]) {
              checkedSamples++;
              if (!isAtlasTileBlack(cache, pi)) {
                nonBlackSamples++;
                break;
              }
            }
          }
        }
        const hasVisibleContent = checkedSamples === 0 || nonBlackSamples > 0;
        if (validCount >= 1 && firstValidIdx >= 0 && hasVisibleContent) {
          let lastValidIdx = firstValidIdx;
          for (let i = 0; i < frameCount; i++) {
            if (cache.validMask[i]) {
              lastValidIdx = i;
            } else {
              try {
                copyTile(lastValidIdx, i);
              } catch (_) {}
            }
          }
          cache.ready = true;
        } else {
          cache.atlas = null;
          cache.validMask = null;
          cache.frameCount = 0;
        }
      }
      cache.extracting = false;
      cleanupExtractor(extractor);
      if (onProgress) onProgress(1);
      if (onDone) onDone();
    }

    safetyTimer = window.setTimeout(finish, IS_MOBILE_MEDIA ? 9000 : 18000);

    function retryWithFallbackUrl() {
      if (settled || started || retriedLoad) return;
      retriedLoad = true;
      try {
        extractor.src = fallbackUrl || srcUrl;
        extractor.load();
      } catch (_) {
        finish();
      }
    }

    if (fallbackUrl && fallbackUrl !== srcUrl) {
      startFallbackTimer = window.setTimeout(() => {
        if (!started && !settled) retryWithFallbackUrl();
      }, 2400);
    }

    function captureFrame(idx) {
      try {
        const vw = extractor.videoWidth || 16;
        const vh = extractor.videoHeight || 9;
        if (extractor.videoWidth && extractor.videoHeight) {
          cache.videoWidth = extractor.videoWidth;
          cache.videoHeight = extractor.videoHeight;
        }
        const dx = (idx % grid.cols) * texW;
        const dy = ((idx / grid.cols) | 0) * texH;
        if (crop) {
          atlasCtx.drawImage(
            extractor,
            crop.x * vw,
            crop.y * vh,
            crop.w * vw,
            crop.h * vh,
            dx,
            dy,
            texW,
            texH
          );
        } else {
          atlasCtx.drawImage(extractor, dx, dy, texW, texH);
        }
        cache.validMask[idx] = 1;
      } catch (_) {}
    }

    function captureNext() {
      if (settled) return;
      window.clearTimeout(seekWatchdog);
      if (frameIdx >= frameCount) {
        if (checkedSamples > 0 && nonBlackSamples === 0) {
          finish();
          return;
        }
        cache.ready = true;
        finish();
        return;
      }
      const dur = Number.isFinite(extractor.duration) && extractor.duration > 0 ? extractor.duration : defaultDur;
      if (storeDuration) cache.durationMs = dur * 1000;

      let t;
      if (isLoop) {
        t = Math.min(Math.max(0.02, dur - 0.03), ((frameIdx + 0.5) / frameCount) * dur);
      } else if (frameIdx === 0) {
        t = Math.min(0.02, dur * 0.1);
      } else if (frameIdx === frameCount - 1) {
        t = Math.max(0.02, dur - 0.03);
      } else {
        t = Math.min(Math.max(0.02, dur - 0.03), 0.02 + (frameIdx / (frameCount - 1)) * Math.max(0.05, dur - 0.05));
      }

      try {
        seekWatchdog = window.setTimeout(() => {
          if (settled || !started) return;
          consecutiveSeekTimeouts++;
          if (IS_MOBILE_MEDIA && consecutiveSeekTimeouts >= 4) {
            finish();
            return;
          }
          frameIdx++;
          captureNext();
        }, IS_MOBILE_MEDIA ? 750 : 1400);
        extractor.currentTime = t;
      } catch (_) {
        finish();
      }
    }

    function startSeeks() {
      if (started || settled) return;
      started = true;
      window.clearTimeout(startFallbackTimer);
      if (extractor.videoWidth && extractor.videoHeight) {
        cache.videoWidth = extractor.videoWidth;
        cache.videoHeight = extractor.videoHeight;
      }
      frameIdx = 0;
      captureNext();
    }

    extractor.addEventListener('error', () => {
      if (!started && !retriedLoad && !settled) {
        window.setTimeout(retryWithFallbackUrl, 120);
        return;
      }
      finish();
    });

    function commitCapturedFrame() {
      if (settled) return;
      if (frameIdx === 0 || frameIdx === 1 || (frameIdx % 8) === 0) {
        checkedSamples++;
        if (!isAtlasTileBlack(cache, frameIdx)) {
          nonBlackSamples++;
        }
      }
      if (frameIdx === 1 && cache.validMask[0] && cache.validMask[1] && isAtlasTileBlack(cache, 0) && !isAtlasTileBlack(cache, 1)) {
        copyTile(1, 0);
      }
      if (onProgress) onProgress((frameIdx + 1) / frameCount);
      frameIdx++;
      captureNext();
    }

    extractor.addEventListener('seeked', () => {
      if (settled) return;
      window.clearTimeout(seekWatchdog);
      seekWatchdog = null;
      consecutiveSeekTimeouts = 0;
      captureFrame(frameIdx);
      if (frameIdx === 0 && !frame0RafRetried && isAtlasTileBlack(cache, 0)) {
        frame0RafRetried = true;
        window.requestAnimationFrame(() => {
          if (settled) return;
          captureFrame(0);
          commitCapturedFrame();
        });
        return;
      }
      commitCapturedFrame();
    });

    extractor.addEventListener('loadeddata', startSeeks, { once: true });
    extractor.addEventListener('canplay', startSeeks, { once: true });

    extractor.load();
    if (extractor.readyState >= 2) {
      startSeeks();
    }
  }

  function startLoopFrameExtraction(onDone, onProgress) {
    extractVideoFramesToCache({
      srcUrl: blobSrcMap['roses-loop.mp4'] || DIRECT_VIDEO_URL_MAP['roses-loop.mp4'],
      fallbackUrl: DIRECT_VIDEO_URL_MAP['roses-loop.mp4'],
      cache: loopFrameCache,
      frameCount: LOOP_FRAME_COUNT,
      texW: LOOP_TEX_W,
      texH: LOOP_TEX_H,
      crop: null,
      isLoop: true,
      defaultDur: 5.95,
      storeDuration: true,
      onDone,
      onProgress,
    });
  }

  function getLiveLoopFrameIndex(nowMs) {
    if (!loopFrameCache.ready || !hasCachedFrames(loopFrameCache)) return -1;
    const wallNow = performance.now();
    if (!loopStartWallMs) loopStartWallMs = wallNow;
    const durMs = loopFrameCache.durationMs || 5950;
    const elapsed = Math.max(0, wallNow - loopStartWallMs) % durMs;
    return Math.min(
      loopFrameCache.frameCount - 1,
      Math.floor((elapsed / durMs) * loopFrameCache.frameCount)
    );
  }

  function startHeartFrameExtraction(onDone, onProgress) {
    extractVideoFramesToCache({
      srcUrl: blobSrcMap['heart-loop.mp4'] || DIRECT_VIDEO_URL_MAP['heart-loop.mp4'],
      fallbackUrl: DIRECT_VIDEO_URL_MAP['heart-loop.mp4'],
      cache: heartFrameCache,
      frameCount: HEART_FRAME_COUNT,
      texW: IS_MOBILE_MEDIA ? 140 : 200,
      texH: IS_MOBILE_MEDIA ? 172 : 244,
      crop: HEART_CROP,
      isLoop: true,
      defaultDur: 5.95,
      storeDuration: true,
      onDone,
      onProgress,
    });
  }

  function renderCachedLoop(cache, fallbackMedia, startWallMs, cachePrefix, defaultDurMs, nowMs, force, brightness, skipDraw) {
    const light = brightness === undefined ? 1 : clamp01(brightness);
    const wallNow = performance.now();
    if (cache.ready && hasCachedFrames(cache)) {
      const durMs = cache.durationMs || defaultDurMs;
      const elapsed = Math.max(0, wallNow - startWallMs) % durMs;
      const idx = Math.min(
        cache.frameCount - 1,
        Math.floor((elapsed / durMs) * cache.frameCount)
      );
      const { cols, rows } = layout;
      if (cols === 0 || rows === 0) return false;
      const renderKey = `${cachePrefix}|${cols}x${rows}|${idx}|${light.toFixed(3)}`;
      if (!force && renderKey === lastRenderKey) return true;

      if (!skipDraw && light >= 0.999) {
        ensureRunsScope(`${cachePrefix}|${cols}x${rows}`);
        const cachedRuns = activeRunsCache.get(idx);
        if (cachedRuns) {
          drawAsciiRuns(layout, cachedRuns);
          lastRenderKey = renderKey;
          return true;
        }
      }

      offCtx.clearRect(0, 0, cols, rows);
      if (!drawCachedFrame(offCtx, cache, idx, 0, 0, cols, rows)) return false;
      computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
      if (!skipDraw) {
        drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer, light, light >= 0.999 ? idx : undefined);
        lastRenderKey = renderKey;
      }
      return true;
    }
    if (fallbackMedia && fallbackMedia.readyState >= 2) {
      if (skipDraw) {
        const { cols, rows, crop } = layout;
        if (cols === 0 || rows === 0) return false;
        offCtx.clearRect(0, 0, cols, rows);
        drawCroppedVideo(offCtx, fallbackMedia, cols, rows, crop, 1);
        computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
        return true;
      }
      return renderMediaAscii(fallbackMedia, null, 0, force, light);
    }
    if (!skipDraw) {
      // Si aún está cargando el respaldo de video en móvil, limpia el lienzo para no congelar la escena anterior
      const { cols, rows, viewW, viewH, fontSize, offsetX, offsetY, cellW, cellH } = layout;
      if (cols > 0 && rows > 0) {
        ctx.fillStyle = '#000000';
        ctx.fillRect(0, 0, viewW, viewH);
        const pulse = 0.4 + 0.4 * Math.sin(wallNow * 0.006);
        ctx.font = `600 ${fontSize}px ${FONT_FAMILY}`;
        ctx.fillStyle = getCachedRgb((255 * pulse) | 0, (160 * pulse) | 0, (185 * pulse) | 0);
        ctx.fillText('···', (offsetX + cols * cellW * 0.48) | 0, (offsetY + rows * cellH * 0.5) | 0);
      }
    }
    return false;
  }

  function renderHeartLoop(nowMs, force, brightness, skipDraw) {
    if (!heartStartWallMs) heartStartWallMs = performance.now();
    return renderCachedLoop(heartFrameCache, heartVideo, heartStartWallMs, 'heart-cache', 5950, nowMs, force, brightness, skipDraw);
  }

  function startBouquetFrameExtraction(onDone, onProgress) {
    extractVideoFramesToCache({
      srcUrl: blobSrcMap['bouquet-loop.mp4'] || DIRECT_VIDEO_URL_MAP['bouquet-loop.mp4'],
      fallbackUrl: DIRECT_VIDEO_URL_MAP['bouquet-loop.mp4'],
      cache: bouquetFrameCache,
      frameCount: BOUQUET_FRAME_COUNT,
      texW: IS_MOBILE_MEDIA ? 156 : 220,
      texH: IS_MOBILE_MEDIA ? 146 : 206,
      crop: BOUQUET_CROP,
      isLoop: true,
      defaultDur: 4.95,
      storeDuration: true,
      onDone,
      onProgress,
    });
  }

  function renderBouquetLoop(nowMs, force, brightness, skipDraw) {
    if (!bouquetStartWallMs) bouquetStartWallMs = performance.now();
    return renderCachedLoop(bouquetFrameCache, bouquetVideo, bouquetStartWallMs, 'bouquet-cache', 4950, nowMs, force, brightness, skipDraw);
  }

  function startPandaFrameExtraction(onDone, onProgress) {
    extractVideoFramesToCache({
      srcUrl: blobSrcMap['panda-loop.mp4'] || DIRECT_VIDEO_URL_MAP['panda-loop.mp4'],
      fallbackUrl: DIRECT_VIDEO_URL_MAP['panda-loop.mp4'],
      cache: pandaFrameCache,
      frameCount: PANDA_FRAME_COUNT,
      texW: IS_MOBILE_MEDIA ? 168 : 240,
      texH: IS_MOBILE_MEDIA ? 108 : 154,
      crop: PANDA_CROP,
      isLoop: true,
      defaultDur: 4.95,
      storeDuration: true,
      onDone,
      onProgress,
    });
  }

  function renderPandaLoop(nowMs, force, brightness, skipDraw) {
    if (!pandaStartWallMs) pandaStartWallMs = performance.now();
    return renderCachedLoop(pandaFrameCache, pandaVideo, pandaStartWallMs, 'panda-cache', 4950, nowMs, force, brightness, skipDraw);
  }

  function pad2(n) {
    return String(Math.max(0, n | 0)).padStart(2, '0');
  }

  function computeCaracasElapsed(nowUtcMs) {
    const safeNow = Math.max(nowUtcMs, LOVE_START_UTC_MS);
    const totalSeconds = Math.max(0, Math.floor((safeNow - LOVE_START_UTC_MS) / 1000));
    const totalHours = Math.floor(totalSeconds / 3600);
    const totalDays = Math.floor(totalSeconds / 86400);
    const hours = Math.floor((totalSeconds % 86400) / 3600);
    const minutes = Math.floor((totalSeconds % 3600) / 60);
    const seconds = totalSeconds % 60;

    const realNowC = new Date(nowUtcMs + CARACAS_OFFSET_MS);
    const caracasClock = `${pad2(realNowC.getUTCHours())}:${pad2(realNowC.getUTCMinutes())}:${pad2(realNowC.getUTCSeconds())}`;
    const isUnlocked = nowUtcMs >= UNLOCK_DEC20_UTC_MS;
    const remMs = Math.max(0, UNLOCK_DEC20_UTC_MS - nowUtcMs);
    const remTotalSec = Math.floor(remMs / 1000);
    const remDays = Math.floor(remTotalSec / 86400);
    const remHours = Math.floor((remTotalSec % 86400) / 3600);
    const remMinutes = Math.floor((remTotalSec % 3600) / 60);
    const remSeconds = remTotalSec % 60;

    return {
      totalHours,
      totalDays,
      hours,
      minutes,
      seconds,
      caracasClock,
      isUnlocked,
      remDays,
      remHours,
      remMinutes,
      remSeconds,
    };
  }

  function drawStylizedHeart(c, cx, cy, size, fillStyle) {
    c.save();
    c.translate(cx, cy);
    c.beginPath();
    c.moveTo(0, size * 0.35);
    c.bezierCurveTo(-size * 0.1, -size * 0.45, -size * 1.15, -size * 0.35, -size * 1.0, size * 0.25);
    c.bezierCurveTo(-size * 0.85, size * 0.78, -size * 0.18, size * 1.05, 0, size * 1.25);
    c.bezierCurveTo(size * 0.18, size * 1.05, size * 0.85, size * 0.78, size * 1.0, size * 0.25);
    c.bezierCurveTo(size * 1.15, -size * 0.35, size * 0.1, -size * 0.45, 0, size * 0.35);
    c.closePath();
    c.fillStyle = fillStyle;
    c.fill();
    c.restore();
  }

  function stampAsciiLine(targetLayout, outR, outG, outB, outChars, rowIdx, text, r, g, b) {
    const { cols, rows } = targetLayout;
    if (rowIdx < 0 || rowIdx >= rows || !text) return;
    const rowOff = rowIdx * cols;
    for (let x = 0; x < cols; x++) {
      outChars[rowOff + x] = ' ';
    }
    const str = text.length > cols - 2 ? text.slice(0, Math.max(1, cols - 2)) : text;
    const startCol = Math.max(0, Math.floor((cols - str.length) * 0.5));
    for (let i = 0; i < str.length; i++) {
      const col = startCol + i;
      if (col >= cols) break;
      const ch = str[i];
      const idx = rowOff + col;
      outChars[idx] = ch;
      if (ch !== ' ') {
        outR[idx] = r;
        outG[idx] = g;
        outB[idx] = b;
      }
    }
  }

  function renderCounterToBuffers(targetLayout, nowUtcMs, outLum, outR, outG, outB, outChars) {
    const { cols, rows, cellW, cellH } = targetLayout;
    if (cols === 0 || rows === 0) return;

    const elapsed = computeCaracasElapsed(nowUtcMs);
    const physRatio = (rows * cellH) / Math.max(1, cols * cellW);
    const cw = 480;
    const ch = Math.max(240, Math.round(cw * physRatio));
    if (counterSrcCanvas.width !== cw || counterSrcCanvas.height !== ch) {
      counterSrcCanvas.width = cw;
      counterSrcCanvas.height = ch;
    }

    counterSrcCtx.fillStyle = '#000000';
    counterSrcCtx.fillRect(0, 0, cw, ch);

    // Emblema superior de corazón latiendo suavemente
    const pulse = 1 + Math.sin(nowUtcMs * 0.005) * 0.05;
    const heartGrad = counterSrcCtx.createLinearGradient(0, ch * 0.04, 0, ch * 0.17);
    heartGrad.addColorStop(0, '#ff8eb0');
    heartGrad.addColorStop(1, '#e6244f');
    drawStylizedHeart(counterSrcCtx, cw * 0.5, ch * 0.082, ch * 0.052 * pulse, heartGrad);

    counterSrcCtx.textAlign = 'center';
    counterSrcCtx.textBaseline = 'middle';

    // Fila 1: Días totales juntos en dígitos ASCII gigantes
    const primaryText = `${elapsed.totalDays} DÍAS`;
    const primaryFontPx = Math.round(ch * 0.21);
    const grad1 = counterSrcCtx.createLinearGradient(0, ch * 0.23, 0, ch * 0.44);
    grad1.addColorStop(0, '#ffffff');
    grad1.addColorStop(1, '#ffd0e0');
    counterSrcCtx.font = `900 ${primaryFontPx}px "Inter", "Segoe UI", system-ui, sans-serif`;
    counterSrcCtx.fillStyle = grad1;
    counterSrcCtx.fillText(primaryText, cw * 0.5, ch * 0.34, cw * 0.92);

    // Fila 2: Horas : Minutos : Segundos en tiempo real
    const clockText = `${pad2(elapsed.hours)}:${pad2(elapsed.minutes)}:${pad2(elapsed.seconds)}`;
    const clockFontPx = Math.round(ch * 0.185);
    const grad2 = counterSrcCtx.createLinearGradient(0, ch * 0.53, 0, ch * 0.74);
    grad2.addColorStop(0, '#ffeef3');
    grad2.addColorStop(0.55, '#ff88ab');
    grad2.addColorStop(1, '#ff4d7d');
    counterSrcCtx.font = `900 ${clockFontPx}px "Inter", "Segoe UI", system-ui, sans-serif`;
    counterSrcCtx.fillStyle = grad2;
    counterSrcCtx.fillText(clockText, cw * 0.5, ch * 0.635, cw * 0.92);

    if (offscreen.width !== cols || offscreen.height !== rows) {
      offscreen.width = cols;
      offscreen.height = rows;
    }
    offCtx.clearRect(0, 0, cols, rows);
    offCtx.drawImage(counterSrcCanvas, 0, 0, cols, rows);
    computeAsciiFromOffscreen(targetLayout, outLum, outR, outG, outB, outChars);

    // Etiquetas ASCII nítidas de 1 celda integradas en el mismo buffer de caracteres
    stampAsciiLine(targetLayout, outR, outG, outB, outChars, Math.round(rows * 0.2), 'DESDE 20 · 05 · 2026 · 12:36', 255, 175, 198);
    stampAsciiLine(
      targetLayout,
      outR,
      outG,
      outB,
      outChars,
      Math.round(rows * 0.47),
      `${elapsed.totalHours} HORAS JUNTOS EN TOTAL`,
      236,
      218,
      224
    );
    stampAsciiLine(targetLayout, outR, outG, outB, outChars, Math.round(rows * 0.77), 'HORAS   MINUTOS   SEGUNDOS', 236, 218, 224);
    stampAsciiLine(
      targetLayout,
      outR,
      outG,
      outB,
      outChars,
      Math.round(rows * 0.85),
      `EN VIVO · CARACAS ${elapsed.caracasClock}`,
      255,
      152,
      182
    );

    const unlockLine = elapsed.isUnlocked
      ? '20 DIC DESBLOQUEADO · TOCA AQUÍ'
      : `20 DIC 2026 · FALTAN ${elapsed.remDays}D ${pad2(elapsed.remHours)}H ${pad2(elapsed.remMinutes)}M`;
    stampAsciiLine(
      targetLayout,
      outR,
      outG,
      outB,
      outChars,
      Math.round(rows * 0.92),
      unlockLine,
      elapsed.isUnlocked ? 255 : 220,
      elapsed.isUnlocked ? 225 : 185,
      elapsed.isUnlocked ? 155 : 198
    );
  }

  function renderCounterScene(nowMs, force) {
    const { cols, rows } = layout;
    if (cols === 0 || rows === 0) return false;
    const nowUtcMs = Date.now();
    const secKey = Math.floor(nowUtcMs / 1000);
    const renderKey = `counter|${cols}x${rows}|${secKey}`;
    if (!force && renderKey === lastRenderKey) return true;
    renderCounterToBuffers(layout, nowUtcMs, lumBuffer, colorR, colorG, colorB, charBuffer);
    drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer, 1);
    lastRenderKey = renderKey;
    return true;
  }

  function renderRosesLoop(nowMs, force) {
    // En móvil prioriza Atlas Sprite-Sheet en RAM (0 MediaCodec activos); en escritorio prioriza loopVideo nativo a 24 FPS
    if (!IS_MOBILE_MEDIA && loopVideo.readyState >= 2 && !loopVideo.paused) {
      return renderMediaAscii(loopVideo, null, 0, force);
    }
    const cachedIdx = getLiveLoopFrameIndex(nowMs);
    if (cachedIdx >= 0) {
      const { cols, rows } = layout;
      if (cols === 0 || rows === 0) return false;
      const renderKey = `loop-cache|${cols}x${rows}|${cachedIdx}`;
      if (!force && renderKey === lastRenderKey) return true;
      ensureRunsScope(`loop-cache|${cols}x${rows}`);
      const cachedRuns = activeRunsCache.get(cachedIdx);
      if (cachedRuns) {
        drawAsciiRuns(layout, cachedRuns);
        lastRenderKey = renderKey;
        return true;
      }
      offCtx.clearRect(0, 0, cols, rows);
      if (!drawCachedFrame(offCtx, loopFrameCache, cachedIdx, 0, 0, cols, rows)) return false;
      computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
      drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer, 1, cachedIdx);
      lastRenderKey = renderKey;
      return true;
    }
    return renderMediaAscii(loopVideo, null, 0, force);
  }

  function renderBloomCrossfade(nowMs, blendAlpha) {
    if (blendAlpha <= 0 || (!IS_MOBILE_MEDIA && loopVideo.readyState >= 2 && !loopVideo.paused)) {
      return renderMediaAscii(video, loopVideo, blendAlpha, false);
    }
    const cachedIdx = getLiveLoopFrameIndex(nowMs);
    if (cachedIdx >= 0) {
      const { cols, rows, crop } = layout;
      if (cols === 0 || rows === 0 || video.readyState < 2) return false;
      const renderKey = `bloom-xfade|${cols}x${rows}|${video.currentTime.toFixed(3)}|${cachedIdx}:${blendAlpha.toFixed(2)}`;
      if (renderKey === lastRenderKey) return true;
      offCtx.clearRect(0, 0, cols, rows);
      drawCroppedVideo(offCtx, video, cols, rows, crop, 1);
      offCtx.save();
      offCtx.globalAlpha = blendAlpha;
      drawCachedFrame(offCtx, loopFrameCache, cachedIdx, 0, 0, cols, rows);
      offCtx.restore();
      computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
      drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer);
      lastRenderKey = renderKey;
      return true;
    }
    return renderMediaAscii(video, loopVideo, blendAlpha, false);
  }

  function startFrameExtraction(srcUrl, cacheKey, onDone, onProgress) {
    const fileKey = cacheKey === 'open' ? 'envelope-open.mp4' : 'envelope-slide.mp4';
    extractVideoFramesToCache({
      srcUrl,
      fallbackUrl: DIRECT_VIDEO_URL_MAP[fileKey],
      cache: frameCaches[cacheKey],
      frameCount: SCRUB_FRAME_COUNT,
      texW: SCRUB_TEX_W,
      texH: SCRUB_TEX_H,
      crop: ENVELOPE_CROP,
      isLoop: false,
      defaultDur: 3,
      storeDuration: false,
      onDone,
      onProgress,
    });
  }

  /**
   * Mapea el progreso físico del deslizamiento [0..1] a los frames activos exactos
   * donde el objeto 3D (solapa o sobre) se mueve en cada video.
   */
  function mapProgressToFrameIndex(type, progress) {
    const p = clamp01(progress);
    const last = SCRUB_FRAME_COUNT - 1;
    if (p >= 0.995) return last;
    if (p <= 0.005) return 0;
    const frac = type === 'open' ? lerp(0.225, 0.789, p) : lerp(0.155, 0.817, p);
    return Math.max(0, Math.min(last, Math.round(frac * last)));
  }

  /**
   * Dibuja instantáneamente el frame correspondiente al progreso de GSAP en arte ASCII HD.
   */
  function renderScrubFrame(type, progress, force) {
    const { cols, rows } = layout;
    if (cols === 0 || rows === 0) return false;

    const frameIdx = mapProgressToFrameIndex(type, progress);
    const drawKey = `${type}|${cols}x${rows}|${frameIdx}`;
    if (!force && drawKey === lastScrubDrawKey) return true;

    const cache = frameCaches[type];
    if (hasCachedFrames(cache)) {
      ensureRunsScope(`scrub-${type}|${cols}x${rows}`);
      const cachedRuns = activeRunsCache.get(frameIdx);
      if (cachedRuns) {
        drawAsciiRuns(layout, cachedRuns);
        lastScrubDrawKey = drawKey;
        return true;
      }
      offCtx.clearRect(0, 0, cols, rows);
      if (drawCachedFrame(offCtx, cache, frameIdx, 0, 0, cols, rows)) {
        computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
        drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer, 1, frameIdx);
        lastScrubDrawKey = drawKey;
        return true;
      }
    }

    // Fallback directo al video si aún no hay frames extraídos
    const mediaEl = type === 'open' ? envelopeOpenVideo : envelopeSlideVideo;
    if (mediaEl.readyState >= 2 && Number.isFinite(mediaEl.duration) && mediaEl.duration > 0) {
      const targetT = (frameIdx / (SCRUB_FRAME_COUNT - 1)) * (mediaEl.duration - 0.01);
      if (Math.abs(mediaEl.currentTime - targetT) > 0.02) {
        try {
          mediaEl.currentTime = targetT;
        } catch (_) {}
      }
      return renderMediaAscii(mediaEl, null, 0, true);
    }
    return false;
  }

  function reset3DTilt() {
    if (!gsapApi) return;
    tiltXTo(0);
    tiltYTo(0);
    scaleTo(1);
    liftYTo(0);
  }

  function apply3DTiltFromInteraction(clientX, clientY, progress, dirSign) {
    if (!gsapApi) return;
    const vw = layout.viewW || window.innerWidth || 1;
    const vh = layout.viewH || window.innerHeight || 1;
    const nx = (clientX / vw - 0.5) * 2; // -1..1
    const ny = (clientY / vh - 0.5) * 2; // -1..1

    const pullBoost = Math.sin(Math.PI * clamp01(progress));
    const rotY = nx * 3.8;
    const rotX = -ny * 3.2 + (dirSign <= 0 ? pullBoost * 3.2 : -pullBoost * 3.2);
    const scale = 1 + pullBoost * 0.026;
    const liftY = dirSign <= 0 ? -pullBoost * 6 : pullBoost * 6;

    tiltXTo(rotX);
    tiltYTo(rotY);
    scaleTo(scale);
    liftYTo(liftY);
  }

  function buildEnvelopeTargetCache() {
    if (envelopeOpenVideo.readyState < 2 && !hasCachedFrames(frameCaches.open)) return null;
    const envLayout = buildLayoutForMode('envelope');
    const { cols, rows, crop } = envLayout;
    const total = cols * rows;

    const eLum = new Float32Array(total);
    const eR = new Uint8ClampedArray(total);
    const eG = new Uint8ClampedArray(total);
    const eB = new Uint8ClampedArray(total);
    const eChars = new Array(total).fill(' ');

    offscreen.width = cols;
    offscreen.height = rows;
    offCtx.clearRect(0, 0, cols, rows);
    if (!drawCachedFrame(offCtx, frameCaches.open, 0, 0, 0, cols, rows)) {
      drawCroppedVideo(offCtx, envelopeOpenVideo, cols, rows, crop, 1);
    }
    computeAsciiFromOffscreen(envLayout, eLum, eR, eG, eB, eChars);

    offscreen.width = layout.cols;
    offscreen.height = layout.rows;

    envTargetCache = { envLayout, r: eR, g: eG, b: eB, chars: eChars };
    return envTargetCache;
  }

  function collectSortedCells(targetLayout, bufR, bufG, bufB, bufChars, customCx, customCy) {
    const { cols, rows, cellW, cellH, offsetX, offsetY, viewW, viewH } = targetLayout;
    const cx = typeof customCx === 'number' ? customCx : viewW * 0.5;
    const cy = typeof customCy === 'number' ? customCy : viewH * 0.5;
    const maxDist = Math.hypot(cx, cy) || 1;
    const list = [];

    for (let y = 0; y < rows; y++) {
      const rowOffset = y * cols;
      const py = offsetY + y * cellH;
      for (let x = 0; x < cols; x++) {
        const idx = rowOffset + x;
        const ch = bufChars[idx];
        if (ch === ' ') continue;
        const px = offsetX + x * cellW;
        const dx = px - cx;
        const dy = py - cy;
        const dist = Math.hypot(dx, dy);
        list.push({
          cellIdx: idx,
          x: px,
          y: py,
          ch,
          r: bufR[idx],
          g: bufG[idx],
          b: bufB[idx],
          dist,
          sortKey: Math.atan2(dy, dx) + (dist / maxDist) * 0.52,
          seed: hash2D(x, y),
        });
      }
    }

    list.sort((a, b) => a.sortKey - b.sortKey);
    return list;
  }

  function sampleLiveMorphRoses(force, nowMs) {
    if (!morphRosesLayout) return;
    const { cols, rows, crop } = morphRosesLayout;

    // En escritorio prioriza loopVideo nativo a 24 FPS; en móvil usa Atlas Sprite-Sheet en RAM
    const roseMedia = !IS_MOBILE_MEDIA && loopVideo.readyState >= 2 && !loopVideo.paused ? loopVideo : null;
    if (roseMedia) {
      const sampleKey = `${roseMedia.id}:${roseMedia.currentTime.toFixed(3)}`;
      if (!force && sampleKey === lastMorphRoseKey) return;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      drawCroppedVideo(offCtx, roseMedia, cols, rows, crop, 1);
      computeAsciiFromOffscreen(morphRosesLayout, morphRoseLum, morphRoseR, morphRoseG, morphRoseB, morphRoseChars);
      lastMorphRoseKey = sampleKey;
      return;
    }

    const cachedIdx = getLiveLoopFrameIndex(nowMs || performance.now());
    if (cachedIdx >= 0) {
      const sampleKey = `loop-cache:${cachedIdx}`;
      if (!force && sampleKey === lastMorphRoseKey) return;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      drawCachedFrame(offCtx, loopFrameCache, cachedIdx, 0, 0, cols, rows);
      computeAsciiFromOffscreen(morphRosesLayout, morphRoseLum, morphRoseR, morphRoseG, morphRoseB, morphRoseChars);
      lastMorphRoseKey = sampleKey;
      return;
    }

    const fallbackMedia = loopVideo.readyState >= 2 ? loopVideo : video;
    if (!fallbackMedia || fallbackMedia.readyState < 2) return;
    const sampleKey = `${fallbackMedia.id}:${fallbackMedia.currentTime.toFixed(3)}`;
    if (!force && sampleKey === lastMorphRoseKey) return;
    if (offscreen.width !== cols || offscreen.height !== rows) {
      offscreen.width = cols;
      offscreen.height = rows;
    }
    offCtx.clearRect(0, 0, cols, rows);
    drawCroppedVideo(offCtx, fallbackMedia, cols, rows, crop, 1);
    computeAsciiFromOffscreen(morphRosesLayout, morphRoseLum, morphRoseR, morphRoseG, morphRoseB, morphRoseChars);
    lastMorphRoseKey = sampleKey;
  }

  function sampleLiveMorphHeart(force, nowMs) {
    if (!morphHeartLayout) return false;
    const { cols, rows, crop } = morphHeartLayout;

    // Prioriza Atlas Sprite-Sheet en RAM (0 contención de decodificador en Android/iOS)
    if (heartFrameCache.ready && hasCachedFrames(heartFrameCache)) {
      const refMs = performance.now();
      if (!heartStartWallMs) heartStartWallMs = refMs;
      const durMs = heartFrameCache.durationMs || 5950;
      const elapsed = Math.max(0, refMs - heartStartWallMs) % durMs;
      const idx = Math.min(
        heartFrameCache.frameCount - 1,
        Math.floor((elapsed / durMs) * heartFrameCache.frameCount)
      );
      const sampleKey = `heart-cache:${idx}`;
      if (!force && sampleKey === lastMorphHeartKey) return true;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      if (!drawCachedFrame(offCtx, heartFrameCache, idx, 0, 0, cols, rows)) return false;
      computeAsciiFromOffscreen(morphHeartLayout, morphHeartLum, morphHeartR, morphHeartG, morphHeartB, morphHeartChars);
      lastMorphHeartKey = sampleKey;
      return true;
    }

    if (heartVideo.readyState >= 2) {
      const sampleKey = `${heartVideo.id}:${heartVideo.currentTime.toFixed(3)}`;
      if (!force && sampleKey === lastMorphHeartKey) return true;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      drawCroppedVideo(offCtx, heartVideo, cols, rows, crop, 1);
      computeAsciiFromOffscreen(morphHeartLayout, morphHeartLum, morphHeartR, morphHeartG, morphHeartB, morphHeartChars);
      lastMorphHeartKey = sampleKey;
      return true;
    }

    return false;
  }

  function sampleLiveMorphBouquet(force, nowMs) {
    if (!morphBouquetLayout) return false;
    const { cols, rows, crop } = morphBouquetLayout;

    if (bouquetFrameCache.ready && hasCachedFrames(bouquetFrameCache)) {
      const refMs = performance.now();
      if (!bouquetStartWallMs) bouquetStartWallMs = refMs;
      const durMs = bouquetFrameCache.durationMs || 4950;
      const elapsed = Math.max(0, refMs - bouquetStartWallMs) % durMs;
      const idx = Math.min(
        bouquetFrameCache.frameCount - 1,
        Math.floor((elapsed / durMs) * bouquetFrameCache.frameCount)
      );
      const sampleKey = `bouquet-cache:${idx}`;
      if (!force && sampleKey === lastMorphBouquetKey) return true;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      if (!drawCachedFrame(offCtx, bouquetFrameCache, idx, 0, 0, cols, rows)) return false;
      computeAsciiFromOffscreen(morphBouquetLayout, morphBouquetLum, morphBouquetR, morphBouquetG, morphBouquetB, morphBouquetChars);
      lastMorphBouquetKey = sampleKey;
      return true;
    }

    if (bouquetVideo.readyState >= 2) {
      const sampleKey = `${bouquetVideo.id}:${bouquetVideo.currentTime.toFixed(3)}`;
      if (!force && sampleKey === lastMorphBouquetKey) return true;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      drawCroppedVideo(offCtx, bouquetVideo, cols, rows, crop, 1);
      computeAsciiFromOffscreen(morphBouquetLayout, morphBouquetLum, morphBouquetR, morphBouquetG, morphBouquetB, morphBouquetChars);
      lastMorphBouquetKey = sampleKey;
      return true;
    }

    return false;
  }

  function sampleLiveMorphPanda(force, nowMs) {
    if (!morphPandaLayout) return false;
    const { cols, rows, crop } = morphPandaLayout;

    if (pandaFrameCache.ready && hasCachedFrames(pandaFrameCache)) {
      const refMs = performance.now();
      if (!pandaStartWallMs) pandaStartWallMs = refMs;
      const durMs = pandaFrameCache.durationMs || 4950;
      const elapsed = Math.max(0, refMs - pandaStartWallMs) % durMs;
      const idx = Math.min(
        pandaFrameCache.frameCount - 1,
        Math.floor((elapsed / durMs) * pandaFrameCache.frameCount)
      );
      const sampleKey = `panda-cache:${idx}`;
      if (!force && sampleKey === lastMorphPandaKey) return true;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      if (!drawCachedFrame(offCtx, pandaFrameCache, idx, 0, 0, cols, rows)) return false;
      computeAsciiFromOffscreen(morphPandaLayout, morphPandaLum, morphPandaR, morphPandaG, morphPandaB, morphPandaChars);
      lastMorphPandaKey = sampleKey;
      return true;
    }

    if (pandaVideo.readyState >= 2) {
      const sampleKey = `${pandaVideo.id}:${pandaVideo.currentTime.toFixed(3)}`;
      if (!force && sampleKey === lastMorphPandaKey) return true;
      if (offscreen.width !== cols || offscreen.height !== rows) {
        offscreen.width = cols;
        offscreen.height = rows;
      }
      offCtx.clearRect(0, 0, cols, rows);
      drawCroppedVideo(offCtx, pandaVideo, cols, rows, crop, 1);
      computeAsciiFromOffscreen(morphPandaLayout, morphPandaLum, morphPandaR, morphPandaG, morphPandaB, morphPandaChars);
      lastMorphPandaKey = sampleKey;
      return true;
    }

    return false;
  }

  function sampleLiveMorphCounter(force) {
    if (!morphCounterLayout) return false;
    const nowUtcMs = Date.now();
    const sec = Math.floor(nowUtcMs / 1000);
    if (!force && sec === lastMorphCounterSec) return true;
    renderCounterToBuffers(
      morphCounterLayout,
      nowUtcMs,
      morphCounterLum,
      morphCounterR,
      morphCounterG,
      morphCounterB,
      morphCounterChars
    );
    lastMorphCounterSec = sec;
    return true;
  }

  function prepareSymbolMorph(direction) {
    if (morphPrepared) return true;
    if (!loopFrameCache.ready && loopVideo.readyState < 2 && video.readyState < 2) return false;
    const envCache = envTargetCache || buildEnvelopeTargetCache();
    if (!envCache) return false;

    const rosesLayout = buildLayoutForMode('roses');
    const rTotal = rosesLayout.cols * rosesLayout.rows;
    morphRosesLayout = rosesLayout;
    if (morphRoseLum.length !== rTotal) {
      morphRoseLum = new Float32Array(rTotal);
      morphRoseR = new Uint8ClampedArray(rTotal);
      morphRoseG = new Uint8ClampedArray(rTotal);
      morphRoseB = new Uint8ClampedArray(rTotal);
      morphRoseChars = new Array(rTotal).fill(' ');
    }
    lastMorphRoseKey = '';
    sampleLiveMorphRoses(true);

    offscreen.width = layout.cols;
    offscreen.height = layout.rows;

    const roseCells = collectSortedCells(rosesLayout, morphRoseR, morphRoseG, morphRoseB, morphRoseChars);
    const envCells = collectSortedCells(envCache.envLayout, envCache.r, envCache.g, envCache.b, envCache.chars);

    const srcList = direction === 'to_envelope' ? roseCells : envCells;
    const dstList = direction === 'to_envelope' ? envCells : roseCells;
    if (srcList.length === 0 || dstList.length === 0) return false;

    morphStartFontSize = direction === 'to_envelope' ? rosesLayout.fontSize : envCache.envLayout.fontSize;
    morphEndFontSize = direction === 'to_envelope' ? envCache.envLayout.fontSize : rosesLayout.fontSize;
    morphDurationMs = direction === 'to_envelope' ? MORPH_DURATION_MS : REVERSE_MORPH_MS;

    const minFs = Math.round(Math.min(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    const maxFs = Math.round(Math.max(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    warmFontRange(minFs, maxFs, ' .,:;-=+*#%@/|\\');
    resetMorphBuckets();

    const cx = rosesLayout.viewW * 0.5;
    const cy = rosesLayout.viewH * 0.5;
    const maxDist = Math.hypot(cx, cy) || 1;

    const rawTotalPairs = Math.max(srcList.length, dstList.length);
    const totalPairs = IS_MOBILE_VIEW && rawTotalPairs > 2200 ? 2200 : rawTotalPairs;
    const particles = new Array(totalPairs);

    let lastDstIdx = -1;
    for (let i = 0; i < totalPairs; i++) {
      const sIdx = Math.floor((i * srcList.length) / totalPairs);
      const dIdx = Math.floor((i * dstList.length) / totalPairs);
      const s = srcList[sIdx];
      const d = dstList[dIdx];
      const isExtra = dIdx === lastDstIdx;
      lastDstIdx = dIdx;

      // Arco orgánico sutil y directo hacia la carta (sin efecto tornado)
      const dx = d.x - s.x;
      const dy = d.y - s.y;
      const dLen = Math.hypot(dx, dy) || 1;
      const px = -dy / dLen;
      const py = dx / dLen;
      const gentleArc = (s.seed - 0.5) * 26;
      const midX = (s.x + d.x) * 0.5 + px * gentleArc;
      const midY = (s.y + d.y) * 0.5 + py * gentleArc - 8;

      particles[i] = {
        roseIdx: direction === 'to_envelope' ? s.cellIdx : d.cellIdx,
        sx: s.x,
        sy: s.y,
        cx: midX,
        cy: midY,
        tx: d.x,
        ty: d.y,
        liveCh: direction === 'to_envelope' ? s.ch : d.ch,
        liveR: direction === 'to_envelope' ? s.r : d.r,
        liveG: direction === 'to_envelope' ? s.g : d.g,
        liveB: direction === 'to_envelope' ? s.b : d.b,
        fixedCh: direction === 'to_envelope' ? d.ch : s.ch,
        fixedR: direction === 'to_envelope' ? d.r : s.r,
        fixedG: direction === 'to_envelope' ? d.g : s.g,
        fixedB: direction === 'to_envelope' ? d.b : s.b,
        delay: (s.dist / maxDist) * 0.14 + s.seed * 0.06,
        fadeOutDuplicate: isExtra,
      };
    }

    morphParticles = particles;
    if (morphNext.length < totalPairs) {
      morphNext = new Int32Array(totalPairs);
      morphActiveBuckets = new Int32Array(totalPairs);
      morphX = new Int16Array(totalPairs);
      morphY = new Int16Array(totalPairs);
      morphCh = new Array(totalPairs);
      morphFadeIdx = new Int32Array(totalPairs);
      morphFadeAlpha = new Float32Array(totalPairs);
    }
    morphPrepared = true;
    morphStartMs = performance.now();
    return true;
  }

  function renderSymbolReorderMorph(nowMs) {
    const wallNow = performance.now();
    if (!morphPrepared && !prepareSymbolMorph(morphDirection)) {
      if (wallNow - morphWaitStartMs > 2200) {
        if (morphDirection === 'to_envelope') {
          loopVideo.pause();
          enterEnvelopeReadyState();
        } else {
          enterRosesLoopFromBack();
        }
        return;
      }
      renderRosesLoop(wallNow, false);
      return;
    }

    const hardMaxMs = (morphDurationMs || MORPH_DURATION_MS) + 2600;
    const elapsed = wallNow - morphStartMs;
    const globalU = (morphWaitStartMs > 0 && wallNow - morphWaitStartMs > hardMaxMs)
      ? 1
      : clamp01(elapsed / morphDurationMs);
    if (globalU >= 1) {
      const toEnv = morphDirection === 'to_envelope';
      morphParticles = [];
      morphPrepared = false;
      resetMorphBuckets();
      if (toEnv) {
        loopVideo.pause();
        enterEnvelopeReadyState();
      } else {
        enterRosesLoopFromBack();
      }
      return;
    }

    sampleLiveMorphRoses(false, wallNow);

    const rawFontSize = lerp(morphStartFontSize, morphEndFontSize, easeInOutCubic(globalU));
    const curFontSize = quantizeMorphFontSize(rawFontSize);

    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, layout.viewW, layout.viewH);

    ctx.font = `600 ${curFontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    const toEnvelope = morphDirection === 'to_envelope';
    const count = morphParticles.length;
    let activeBucketCount = 0;
    let fadeCount = 0;

    for (let i = 0; i < count; i++) {
      const p = morphParticles[i];

      const liveChNow = morphRoseChars[p.roseIdx];
      if (liveChNow !== undefined && liveChNow !== ' ') {
        p.liveCh = liveChNow;
        p.liveR = morphRoseR[p.roseIdx];
        p.liveG = morphRoseG[p.roseIdx];
        p.liveB = morphRoseB[p.roseIdx];
      }

      const sr = toEnvelope ? p.liveR : p.fixedR;
      const sg = toEnvelope ? p.liveG : p.fixedG;
      const sb = toEnvelope ? p.liveB : p.fixedB;
      const tr = toEnvelope ? p.fixedR : p.liveR;
      const tg = toEnvelope ? p.fixedG : p.liveG;
      const tb = toEnvelope ? p.fixedB : p.liveB;
      const sCh = toEnvelope ? p.liveCh : p.fixedCh;
      const tCh = toEnvelope ? p.fixedCh : p.liveCh;

      const localRaw = (globalU - p.delay) / (1 - p.delay);
      let x;
      let y;
      let r;
      let g;
      let b;
      let ch;

      if (localRaw <= 0) {
        x = p.sx | 0;
        y = p.sy | 0;
        r = sr;
        g = sg;
        b = sb;
        ch = sCh;
      } else {
        const u = localRaw >= 1 ? 1 : easeInOutCubic(localRaw);
        const invU = 1 - u;

        x = (invU * invU * p.sx + 2 * invU * u * p.cx + u * u * p.tx) | 0;
        y = (invU * invU * p.sy + 2 * invU * u * p.cy + u * u * p.ty) | 0;

        const colorT = smoothstep(0.12, 0.88, u);
        const shimmer = Math.sin(Math.PI * u) * 18;
        r = Math.min(255, (lerp(sr, tr, colorT) + shimmer) | 0);
        g = Math.min(255, (lerp(sg, tg, colorT) + shimmer * 0.9) | 0);
        b = Math.min(255, (lerp(sb, tb, colorT) + shimmer * 0.7) | 0);
        ch = u < 0.6 ? sCh : tCh;

        if (p.fadeOutDuplicate && u > 0.8) {
          const alpha = 1 - smoothstep(0.8, 1, u);
          if (alpha <= 0.04) continue;
          morphX[i] = x;
          morphY[i] = y;
          morphCh[i] = ch;
          morphFadeIdx[fadeCount] = i;
          morphFadeAlpha[fadeCount] = Math.round(alpha * 20) * 0.05;
          morphNext[i] = getCachedRgb5(r, g, b);
          fadeCount++;
          continue;
        }
      }

      morphX[i] = x;
      morphY[i] = y;
      morphCh[i] = ch;

      const key = getCachedRgb5(r, g, b);
      const head = morphBucketHead[key];
      if (head === -1) {
        morphActiveBuckets[activeBucketCount++] = key;
      }
      morphNext[i] = head;
      morphBucketHead[key] = i;
    }

    flushMorphBuckets(count, activeBucketCount, fadeCount);

    if (globalU >= 1) {
      morphParticles = [];
      if (toEnvelope) {
        loopVideo.pause();
        enterEnvelopeReadyState();
      } else {
        enterRosesLoopFromBack();
      }
    }
  }

  function prepareHeartMorph() {
    if (!puzzleGeom || layout.mode !== 'puzzle') return false;

    // Captura exacta de los símbolos ASCII del rompecabezas encajado antes de muestrear heart-loop
    puzzleAnimState.brightness = 1;
    puzzleAnimState.swapProgress = 1;
    puzzleAnimState.outlineReveal = 1;
    if (offscreen.width !== layout.cols || offscreen.height !== layout.rows) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
    }
    renderHeartPuzzle(performance.now(), true);

    const srcPivotX = puzzleGeom.slotCx;
    const srcPivotY = puzzleGeom.slotCy;
    const srcList = collectSortedCells(layout, colorR, colorG, colorB, charBuffer, srcPivotX, srcPivotY);
    if (srcList.length === 0) return false;

    const heartLayout = buildLayoutForMode('heart');
    const hTotal = heartLayout.cols * heartLayout.rows;
    morphHeartLayout = heartLayout;
    if (morphHeartLum.length !== hTotal) {
      morphHeartLum = new Float32Array(hTotal);
      morphHeartR = new Uint8ClampedArray(hTotal);
      morphHeartG = new Uint8ClampedArray(hTotal);
      morphHeartB = new Uint8ClampedArray(hTotal);
      morphHeartChars = new Array(hTotal).fill(' ');
    }
    lastMorphHeartKey = '';
    if (!sampleLiveMorphHeart(true, performance.now())) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    const hGridW = heartLayout.cols * heartLayout.cellW;
    const hGridH = heartLayout.rows * heartLayout.cellH;
    const dstPivotX = heartLayout.offsetX + ((0.326 - HEART_CROP.x) / HEART_CROP.w) * hGridW;
    const dstPivotY = heartLayout.offsetY + ((0.494 - HEART_CROP.y) / HEART_CROP.h) * hGridH;
    const dstList = collectSortedCells(heartLayout, morphHeartR, morphHeartG, morphHeartB, morphHeartChars, dstPivotX, dstPivotY);
    if (dstList.length === 0) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    morphStartFontSize = layout.fontSize;
    morphEndFontSize = heartLayout.fontSize;
    morphDurationMs = HEART_MORPH_DURATION_MS;
    heartMorphPivotX = (srcPivotX + dstPivotX) * 0.5;
    heartMorphPivotY = (srcPivotY + dstPivotY) * 0.5;

    const minFs = Math.round(Math.min(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    const maxFs = Math.round(Math.max(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    warmFontRange(minFs, maxFs, ' .,:;-=+*#%@/|\\');
    resetMorphBuckets();

    let maxSrcDist = 1;
    for (let i = 0; i < srcList.length; i++) {
      if (srcList[i].dist > maxSrcDist) maxSrcDist = srcList[i].dist;
    }
    heartMorphMaxDist = maxSrcDist;

    const rawTotalPairs = Math.max(srcList.length, dstList.length);
    const totalPairs = IS_MOBILE_VIEW && rawTotalPairs > 2200 ? 2200 : rawTotalPairs;
    const particles = new Array(totalPairs);

    let lastDstIdx = -1;
    for (let i = 0; i < totalPairs; i++) {
      const sIdx = Math.floor((i * srcList.length) / totalPairs);
      const dIdx = Math.floor((i * dstList.length) / totalPairs);
      const s = srcList[sIdx];
      const d = dstList[dIdx];
      const isExtra = dIdx === lastDstIdx;
      lastDstIdx = dIdx;

      const maxC = Math.max(s.r, s.g, s.b);
      const minC = Math.min(s.r, s.g, s.b);
      const isOutline = (s.r - Math.max(s.g, s.b) < 55) && (maxC - minC < 72) && minC > 90 && maxC > 110;

      const rx = s.x - srcPivotX;
      const ry = s.y - srcPivotY;
      const rDist = Math.hypot(rx, ry) || 1;
      const radUx = rx / rDist;
      const radUy = ry / rDist;
      const tanUx = -radUy;
      const tanUy = radUx;
      const rNorm = clamp01(s.dist / maxSrcDist);

      const radialLift = isOutline ? (26 + s.seed * 34) : (10 + rNorm * 22 + (s.seed - 0.5) * 14);
      const swirlDir = isOutline ? 1 : ((i & 1) === 0 ? 1 : -0.65);
      const swirlMag = (isOutline ? (34 + s.seed * 24) : (16 + s.seed * 20)) * swirlDir;
      const midX = (s.x + d.x) * 0.5 + radUx * radialLift + tanUx * swirlMag;
      const midY = (s.y + d.y) * 0.5 + radUy * radialLift + tanUy * swirlMag - (isOutline ? 14 : 6);

      const delay = isOutline ? (0.14 + s.seed * 0.14) : (rNorm * 0.18 + s.seed * 0.08);

      particles[i] = {
        heartIdx: d.cellIdx,
        sx: s.x,
        sy: s.y,
        cx: midX,
        cy: midY,
        tx: d.x,
        ty: d.y,
        sr: s.r,
        sg: s.g,
        sb: s.b,
        sCh: s.ch,
        liveR: d.r,
        liveG: d.g,
        liveB: d.b,
        liveCh: d.ch,
        delay,
        seed: s.seed,
        isOutline,
        fadeOutDuplicate: isExtra,
      };
    }

    morphParticles = particles;
    if (morphNext.length < totalPairs) {
      morphNext = new Int32Array(totalPairs);
      morphActiveBuckets = new Int32Array(totalPairs);
      morphX = new Int16Array(totalPairs);
      morphY = new Int16Array(totalPairs);
      morphCh = new Array(totalPairs);
      morphFadeIdx = new Int32Array(totalPairs);
      morphFadeAlpha = new Float32Array(totalPairs);
    }
    morphPrepared = true;
    morphStartMs = performance.now();
    return true;
  }

  let morphWaitStartMs = 0;

  function renderHeartMorph(nowMs) {
    const wallNow = performance.now();
    if (!morphPrepared) {
      if (!prepareHeartMorph()) {
        if (!heartFrameCache.ready && heartVideo.readyState < 2) {
          ensureFallbackVideoPlaying(heartVideo, 'heart-loop.mp4', false);
        }
        if (wallNow - morphWaitStartMs > 2200) {
          enterHeartScene(true);
        }
        return;
      }
    }

    const hardMaxMs = (morphDurationMs || HEART_MORPH_DURATION_MS) + 2600;
    const elapsed = wallNow - morphStartMs;
    const globalU = (morphWaitStartMs > 0 && wallNow - morphWaitStartMs > hardMaxMs)
      ? 1
      : clamp01(elapsed / morphDurationMs);
    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      resetMorphBuckets();
      enterHeartScene(true);
      return;
    }

    sampleLiveMorphHeart(false, wallNow);

    const rawFontSize = lerp(morphStartFontSize, morphEndFontSize, easeInOutCubic(globalU));
    const curFontSize = quantizeMorphFontSize(rawFontSize);

    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, layout.viewW, layout.viewH);

    ctx.font = `600 ${curFontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    // Onda expansiva en forma de corazón formada por símbolos ASCII al iniciar la transformación
    if (globalU > 0.02 && globalU < 0.64) {
      const ringU = clamp01((globalU - 0.02) / 0.62);
      const ringEase = 1 - Math.pow(1 - ringU, 3);
      const ringFade = Math.sin(ringU * Math.PI) * (1 - ringU * 0.45);
      if (ringFade > 0.02) {
        const scale = (heartMorphMaxDist / 16) * lerp(0.28, 1.55, ringEase);
        const ringCh = ringU < 0.25 ? '*' : ringU < 0.55 ? '+' : ':';
        ctx.globalAlpha = 1;
        ctx.fillStyle = getCachedRgb((255 * ringFade) | 0, (165 * ringFade) | 0, (190 * ringFade) | 0);
        const steps = 56;
        for (let k = 0; k < steps; k++) {
          const a = (k / steps) * Math.PI * 2;
          const sinA = Math.sin(a);
          const hx = 16 * sinA * sinA * sinA;
          const hy = -(13 * Math.cos(a) - 5 * Math.cos(2 * a) - 2 * Math.cos(3 * a) - Math.cos(4 * a));
          ctx.fillText(ringCh, (heartMorphPivotX + hx * scale) | 0, (heartMorphPivotY + hy * scale) | 0);
        }
      }
    }

    const preSwell = Math.sin(clamp01(globalU / 0.24) * Math.PI) * 0.032;
    const count = morphParticles.length;
    let activeBucketCount = 0;
    let fadeCount = 0;

    for (let i = 0; i < count; i++) {
      const p = morphParticles[i];

      const liveChNow = morphHeartChars[p.heartIdx];
      if (liveChNow !== undefined && liveChNow !== ' ') {
        p.liveCh = liveChNow;
        p.liveR = morphHeartR[p.heartIdx];
        p.liveG = morphHeartG[p.heartIdx];
        p.liveB = morphHeartB[p.heartIdx];
      }

      const localRaw = (globalU - p.delay) / (1 - p.delay);
      let x;
      let y;
      let r;
      let g;
      let b;
      let ch;

      if (localRaw <= 0) {
        x = (p.sx + (p.sx - heartMorphPivotX) * preSwell) | 0;
        y = (p.sy + (p.sy - heartMorphPivotY) * preSwell) | 0;
        r = p.sr;
        g = p.sg;
        b = p.sb;
        ch = p.sCh;
      } else {
        const u = localRaw >= 1 ? 1 : easeInOutCubic(localRaw);
        const invU = 1 - u;

        x = (invU * invU * p.sx + 2 * invU * u * p.cx + u * u * p.tx) | 0;
        y = (invU * invU * p.sy + 2 * invU * u * p.cy + u * u * p.ty) | 0;

        const colorT = smoothstep(0.14, 0.86, u);
        const shimmer = Math.pow(Math.sin(Math.PI * u), 1.35) * (p.isOutline ? 95 : 54);
        r = Math.min(255, (lerp(p.sr, p.liveR, colorT) + shimmer) | 0);
        g = Math.min(255, (lerp(p.sg, p.liveG, colorT) + shimmer * (p.isOutline ? 0.84 : 0.42)) | 0);
        b = Math.min(255, (lerp(p.sb, p.liveB, colorT) + shimmer * (p.isOutline ? 0.90 : 0.52)) | 0);

        if (u <= 0.36) {
          ch = p.sCh;
        } else if (u < 0.62) {
          ch = HEART_ALCHEMY_GLYPHS[Math.floor(p.seed * 19 + u * 12) % HEART_ALCHEMY_GLYPHS.length];
        } else {
          ch = p.liveCh;
        }

        if (p.fadeOutDuplicate && u > 0.78) {
          const alpha = 1 - smoothstep(0.78, 1, u);
          if (alpha <= 0.04) continue;
          morphX[i] = x;
          morphY[i] = y;
          morphCh[i] = ch;
          morphFadeIdx[fadeCount] = i;
          morphFadeAlpha[fadeCount] = Math.round(alpha * 20) * 0.05;
          morphNext[i] = getCachedRgb5(r, g, b);
          fadeCount++;
          continue;
        }
      }

      morphX[i] = x;
      morphY[i] = y;
      morphCh[i] = ch;

      const key = getCachedRgb5(r, g, b);
      const head = morphBucketHead[key];
      if (head === -1) {
        morphActiveBuckets[activeBucketCount++] = key;
      }
      morphNext[i] = head;
      morphBucketHead[key] = i;
    }

    flushMorphBuckets(count, activeBucketCount, fadeCount);

    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      enterHeartScene(true);
    }
  }

  function prepareBouquetMorph() {
    if (layout.mode !== 'heart') return false;
    if (offscreen.width !== layout.cols || offscreen.height !== layout.rows) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
    }
    renderHeartLoop(performance.now(), true, 1, true);

    const hGridW = layout.cols * layout.cellW;
    const hGridH = layout.rows * layout.cellH;
    const srcPivotX = layout.offsetX + ((0.326 - HEART_CROP.x) / HEART_CROP.w) * hGridW;
    const srcPivotY = layout.offsetY + ((0.494 - HEART_CROP.y) / HEART_CROP.h) * hGridH;
    const srcList = collectSortedCells(layout, colorR, colorG, colorB, charBuffer, srcPivotX, srcPivotY);
    if (srcList.length === 0) return false;

    const bouquetLayout = buildLayoutForMode('bouquet');
    const bTotal = bouquetLayout.cols * bouquetLayout.rows;
    morphBouquetLayout = bouquetLayout;
    if (morphBouquetLum.length !== bTotal) {
      morphBouquetLum = new Float32Array(bTotal);
      morphBouquetR = new Uint8ClampedArray(bTotal);
      morphBouquetG = new Uint8ClampedArray(bTotal);
      morphBouquetB = new Uint8ClampedArray(bTotal);
      morphBouquetChars = new Array(bTotal).fill(' ');
    }
    lastMorphBouquetKey = '';
    if (!sampleLiveMorphBouquet(true, performance.now())) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    const bGridW = bouquetLayout.cols * bouquetLayout.cellW;
    const bGridH = bouquetLayout.rows * bouquetLayout.cellH;
    const dstPivotX = bouquetLayout.offsetX + bGridW * 0.5;
    const dstPivotY = bouquetLayout.offsetY + bGridH * 0.5;
    const dstList = collectSortedCells(bouquetLayout, morphBouquetR, morphBouquetG, morphBouquetB, morphBouquetChars, dstPivotX, dstPivotY);
    if (dstList.length === 0) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    morphStartFontSize = layout.fontSize;
    morphEndFontSize = bouquetLayout.fontSize;
    morphDurationMs = HEART_MORPH_DURATION_MS;
    heartMorphPivotX = (srcPivotX + dstPivotX) * 0.5;
    heartMorphPivotY = (srcPivotY + dstPivotY) * 0.5;

    const minFs = Math.round(Math.min(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    const maxFs = Math.round(Math.max(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    warmFontRange(minFs, maxFs, ' .,:;-=+*#%@/|\\');
    resetMorphBuckets();

    let maxSrcDist = 1;
    for (let i = 0; i < srcList.length; i++) {
      if (srcList[i].dist > maxSrcDist) maxSrcDist = srcList[i].dist;
    }
    heartMorphMaxDist = maxSrcDist;

    const rawTotalPairs = Math.max(srcList.length, dstList.length);
    const totalPairs = IS_MOBILE_VIEW && rawTotalPairs > 2200 ? 2200 : rawTotalPairs;
    const particles = new Array(totalPairs);

    let lastDstIdx = -1;
    for (let i = 0; i < totalPairs; i++) {
      const sIdx = Math.floor((i * srcList.length) / totalPairs);
      const dIdx = Math.floor((i * dstList.length) / totalPairs);
      const s = srcList[sIdx];
      const d = dstList[dIdx];
      const isExtra = dIdx === lastDstIdx;
      lastDstIdx = dIdx;

      const rx = s.x - srcPivotX;
      const ry = s.y - srcPivotY;
      const rDist = Math.hypot(rx, ry) || 1;
      const radUx = rx / rDist;
      const radUy = ry / rDist;
      const tanUx = -radUy;
      const tanUy = radUx;
      const rNorm = clamp01(s.dist / maxSrcDist);

      const radialLift = 12 + rNorm * 24 + (s.seed - 0.5) * 16;
      const swirlDir = (i & 1) === 0 ? 1 : -0.7;
      const swirlMag = (18 + s.seed * 22) * swirlDir;
      const midX = (s.x + d.x) * 0.5 + radUx * radialLift + tanUx * swirlMag;
      const midY = (s.y + d.y) * 0.5 + radUy * radialLift + tanUy * swirlMag - 8;

      particles[i] = {
        bouquetIdx: d.cellIdx,
        sx: s.x,
        sy: s.y,
        cx: midX,
        cy: midY,
        tx: d.x,
        ty: d.y,
        sr: s.r,
        sg: s.g,
        sb: s.b,
        sCh: s.ch,
        liveR: d.r,
        liveG: d.g,
        liveB: d.b,
        liveCh: d.ch,
        delay: rNorm * 0.18 + s.seed * 0.08,
        seed: s.seed,
        fadeOutDuplicate: isExtra,
      };
    }

    morphParticles = particles;
    if (morphNext.length < totalPairs) {
      morphNext = new Int32Array(totalPairs);
      morphActiveBuckets = new Int32Array(totalPairs);
      morphX = new Int16Array(totalPairs);
      morphY = new Int16Array(totalPairs);
      morphCh = new Array(totalPairs);
      morphFadeIdx = new Int32Array(totalPairs);
      morphFadeAlpha = new Float32Array(totalPairs);
    }
    morphPrepared = true;
    morphStartMs = performance.now();
    return true;
  }

  function renderBouquetMorph(nowMs) {
    const wallNow = performance.now();
    if (!morphPrepared && !prepareBouquetMorph()) {
      if (!bouquetFrameCache.ready && bouquetVideo.readyState < 2) {
        ensureFallbackVideoPlaying(bouquetVideo, 'bouquet-loop.mp4', false);
      }
      if (wallNow - morphWaitStartMs > 2200) {
        enterBouquetScene(true);
        return;
      }
      renderHeartLoop(wallNow, false, 1);
      return;
    }

    const hardMaxMs = (morphDurationMs || HEART_MORPH_DURATION_MS) + 2600;
    const elapsed = wallNow - morphStartMs;
    const globalU = (morphWaitStartMs > 0 && wallNow - morphWaitStartMs > hardMaxMs)
      ? 1
      : clamp01(elapsed / morphDurationMs);
    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      resetMorphBuckets();
      enterBouquetScene(true);
      return;
    }

    sampleLiveMorphBouquet(false, wallNow);

    const rawFontSize = lerp(morphStartFontSize, morphEndFontSize, easeInOutCubic(globalU));
    const curFontSize = quantizeMorphFontSize(rawFontSize);

    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, layout.viewW, layout.viewH);

    ctx.font = `600 ${curFontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    // Onda floral dorado-rosada de símbolos ASCII al transformarse hacia el ramo
    if (globalU > 0.02 && globalU < 0.62) {
      const ringU = clamp01((globalU - 0.02) / 0.6);
      const ringEase = 1 - Math.pow(1 - ringU, 3);
      const ringFade = Math.sin(ringU * Math.PI) * (1 - ringU * 0.45);
      if (ringFade > 0.02) {
        const baseRad = heartMorphMaxDist * lerp(0.28, 1.52, ringEase);
        const ringCh = ringU < 0.25 ? '*' : ringU < 0.55 ? '+' : ':';
        ctx.globalAlpha = 1;
        ctx.fillStyle = getCachedRgb((255 * ringFade) | 0, (205 * ringFade) | 0, (130 * ringFade) | 0);
        const steps = 56;
        for (let k = 0; k < steps; k++) {
          const a = (k / steps) * Math.PI * 2;
          const rad = baseRad * (0.85 + 0.15 * Math.cos(6 * a));
          ctx.fillText(
            ringCh,
            (heartMorphPivotX + Math.cos(a) * rad) | 0,
            (heartMorphPivotY + Math.sin(a) * rad) | 0
          );
        }
      }
    }

    const preSwell = Math.sin(clamp01(globalU / 0.24) * Math.PI) * 0.032;
    const count = morphParticles.length;
    let activeBucketCount = 0;
    let fadeCount = 0;

    for (let i = 0; i < count; i++) {
      const p = morphParticles[i];

      const liveChNow = morphBouquetChars[p.bouquetIdx];
      if (liveChNow !== undefined && liveChNow !== ' ') {
        p.liveCh = liveChNow;
        p.liveR = morphBouquetR[p.bouquetIdx];
        p.liveG = morphBouquetG[p.bouquetIdx];
        p.liveB = morphBouquetB[p.bouquetIdx];
      }

      const localRaw = (globalU - p.delay) / (1 - p.delay);
      let x;
      let y;
      let r;
      let g;
      let b;
      let ch;

      if (localRaw <= 0) {
        x = (p.sx + (p.sx - heartMorphPivotX) * preSwell) | 0;
        y = (p.sy + (p.sy - heartMorphPivotY) * preSwell) | 0;
        r = p.sr;
        g = p.sg;
        b = p.sb;
        ch = p.sCh;
      } else {
        const u = localRaw >= 1 ? 1 : easeInOutCubic(localRaw);
        const invU = 1 - u;

        x = (invU * invU * p.sx + 2 * invU * u * p.cx + u * u * p.tx) | 0;
        y = (invU * invU * p.sy + 2 * invU * u * p.cy + u * u * p.ty) | 0;

        const colorT = smoothstep(0.14, 0.86, u);
        const shimmer = Math.pow(Math.sin(Math.PI * u), 1.35) * 56;
        r = Math.min(255, (lerp(p.sr, p.liveR, colorT) + shimmer) | 0);
        g = Math.min(255, (lerp(p.sg, p.liveG, colorT) + shimmer * 0.6) | 0);
        b = Math.min(255, (lerp(p.sb, p.liveB, colorT) + shimmer * 0.65) | 0);

        if (u <= 0.36) {
          ch = p.sCh;
        } else if (u < 0.62) {
          ch = HEART_ALCHEMY_GLYPHS[Math.floor(p.seed * 19 + u * 12) % HEART_ALCHEMY_GLYPHS.length];
        } else {
          ch = p.liveCh;
        }

        if (p.fadeOutDuplicate && u > 0.78) {
          const alpha = 1 - smoothstep(0.78, 1, u);
          if (alpha <= 0.04) continue;
          morphX[i] = x;
          morphY[i] = y;
          morphCh[i] = ch;
          morphFadeIdx[fadeCount] = i;
          morphFadeAlpha[fadeCount] = Math.round(alpha * 20) * 0.05;
          morphNext[i] = getCachedRgb5(r, g, b);
          fadeCount++;
          continue;
        }
      }

      morphX[i] = x;
      morphY[i] = y;
      morphCh[i] = ch;

      const key = getCachedRgb5(r, g, b);
      const head = morphBucketHead[key];
      if (head === -1) {
        morphActiveBuckets[activeBucketCount++] = key;
      }
      morphNext[i] = head;
      morphBucketHead[key] = i;
    }

    flushMorphBuckets(count, activeBucketCount, fadeCount);

    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      enterBouquetScene(true);
    }
  }

  function preparePandaMorph() {
    if (layout.mode !== 'bouquet') return false;
    if (offscreen.width !== layout.cols || offscreen.height !== layout.rows) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
    }
    renderBouquetLoop(performance.now(), true, 1, true);

    const bGridW = layout.cols * layout.cellW;
    const bGridH = layout.rows * layout.cellH;
    const srcPivotX = layout.offsetX + bGridW * 0.5;
    const srcPivotY = layout.offsetY + bGridH * 0.5;
    const srcList = collectSortedCells(layout, colorR, colorG, colorB, charBuffer, srcPivotX, srcPivotY);
    if (srcList.length === 0) return false;

    const pandaLayout = buildLayoutForMode('panda');
    const pTotal = pandaLayout.cols * pandaLayout.rows;
    morphPandaLayout = pandaLayout;
    if (morphPandaLum.length !== pTotal) {
      morphPandaLum = new Float32Array(pTotal);
      morphPandaR = new Uint8ClampedArray(pTotal);
      morphPandaG = new Uint8ClampedArray(pTotal);
      morphPandaB = new Uint8ClampedArray(pTotal);
      morphPandaChars = new Array(pTotal).fill(' ');
    }
    lastMorphPandaKey = '';
    if (!sampleLiveMorphPanda(true, performance.now())) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    const pGridW = pandaLayout.cols * pandaLayout.cellW;
    const pGridH = pandaLayout.rows * pandaLayout.cellH;
    const dstPivotX = pandaLayout.offsetX + pGridW * 0.5;
    const dstPivotY = pandaLayout.offsetY + pGridH * 0.5;
    const dstList = collectSortedCells(pandaLayout, morphPandaR, morphPandaG, morphPandaB, morphPandaChars, dstPivotX, dstPivotY);
    if (dstList.length === 0) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    morphStartFontSize = layout.fontSize;
    morphEndFontSize = pandaLayout.fontSize;
    morphDurationMs = HEART_MORPH_DURATION_MS;
    heartMorphPivotX = (srcPivotX + dstPivotX) * 0.5;
    heartMorphPivotY = (srcPivotY + dstPivotY) * 0.5;

    const minFs = Math.round(Math.min(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    const maxFs = Math.round(Math.max(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    warmFontRange(minFs, maxFs, ' .,:;-=+*#%@/|\\');
    resetMorphBuckets();

    let maxSrcDist = 1;
    for (let i = 0; i < srcList.length; i++) {
      if (srcList[i].dist > maxSrcDist) maxSrcDist = srcList[i].dist;
    }
    heartMorphMaxDist = maxSrcDist;

    const rawTotalPairs = Math.max(srcList.length, dstList.length);
    const totalPairs = IS_MOBILE_VIEW && rawTotalPairs > 2200 ? 2200 : rawTotalPairs;
    const particles = new Array(totalPairs);

    let lastDstIdx = -1;
    for (let i = 0; i < totalPairs; i++) {
      const sIdx = Math.floor((i * srcList.length) / totalPairs);
      const dIdx = Math.floor((i * dstList.length) / totalPairs);
      const s = srcList[sIdx];
      const d = dstList[dIdx];
      const isExtra = dIdx === lastDstIdx;
      lastDstIdx = dIdx;

      const rx = s.x - srcPivotX;
      const ry = s.y - srcPivotY;
      const rDist = Math.hypot(rx, ry) || 1;
      const radUx = rx / rDist;
      const radUy = ry / rDist;
      const tanUx = -radUy;
      const tanUy = radUx;
      const rNorm = clamp01(s.dist / maxSrcDist);

      const radialLift = 12 + rNorm * 24 + (s.seed - 0.5) * 16;
      const swirlDir = (i & 1) === 0 ? 1 : -0.7;
      const swirlMag = (18 + s.seed * 22) * swirlDir;
      const midX = (s.x + d.x) * 0.5 + radUx * radialLift + tanUx * swirlMag;
      const midY = (s.y + d.y) * 0.5 + radUy * radialLift + tanUy * swirlMag - 8;

      particles[i] = {
        pandaIdx: d.cellIdx,
        sx: s.x,
        sy: s.y,
        cx: midX,
        cy: midY,
        tx: d.x,
        ty: d.y,
        sr: s.r,
        sg: s.g,
        sb: s.b,
        sCh: s.ch,
        liveR: d.r,
        liveG: d.g,
        liveB: d.b,
        liveCh: d.ch,
        delay: rNorm * 0.18 + s.seed * 0.08,
        seed: s.seed,
        fadeOutDuplicate: isExtra,
      };
    }

    morphParticles = particles;
    if (morphNext.length < totalPairs) {
      morphNext = new Int32Array(totalPairs);
      morphActiveBuckets = new Int32Array(totalPairs);
      morphX = new Int16Array(totalPairs);
      morphY = new Int16Array(totalPairs);
      morphCh = new Array(totalPairs);
      morphFadeIdx = new Int32Array(totalPairs);
      morphFadeAlpha = new Float32Array(totalPairs);
    }
    morphPrepared = true;
    morphStartMs = performance.now();
    return true;
  }

  function renderPandaMorph(nowMs) {
    const wallNow = performance.now();
    if (!morphPrepared && !preparePandaMorph()) {
      if (!pandaFrameCache.ready && pandaVideo.readyState < 2) {
        ensureFallbackVideoPlaying(pandaVideo, 'panda-loop.mp4', false);
      }
      if (wallNow - morphWaitStartMs > 2200) {
        enterPandaScene(true);
        return;
      }
      renderBouquetLoop(wallNow, false, 1);
      return;
    }

    const hardMaxMs = (morphDurationMs || HEART_MORPH_DURATION_MS) + 2600;
    const elapsed = wallNow - morphStartMs;
    const globalU = (morphWaitStartMs > 0 && wallNow - morphWaitStartMs > hardMaxMs)
      ? 1
      : clamp01(elapsed / morphDurationMs);
    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      resetMorphBuckets();
      enterPandaScene(true);
      return;
    }

    sampleLiveMorphPanda(false, wallNow);

    const rawFontSize = lerp(morphStartFontSize, morphEndFontSize, easeInOutCubic(globalU));
    const curFontSize = quantizeMorphFontSize(rawFontSize);

    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, layout.viewW, layout.viewH);

    ctx.font = `600 ${curFontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    // Onda expansiva azul-plateada en símbolos ASCII hacia SIX SEVENSITO
    if (globalU > 0.02 && globalU < 0.62) {
      const ringU = clamp01((globalU - 0.02) / 0.6);
      const ringEase = 1 - Math.pow(1 - ringU, 3);
      const ringFade = Math.sin(ringU * Math.PI) * (1 - ringU * 0.45);
      if (ringFade > 0.02) {
        const baseRad = heartMorphMaxDist * lerp(0.28, 1.52, ringEase);
        const ringCh = ringU < 0.25 ? '*' : ringU < 0.55 ? '+' : ':';
        ctx.globalAlpha = 1;
        ctx.fillStyle = getCachedRgb((175 * ringFade) | 0, (220 * ringFade) | 0, (255 * ringFade) | 0);
        const steps = 56;
        for (let k = 0; k < steps; k++) {
          const a = (k / steps) * Math.PI * 2;
          const rad = baseRad * (0.86 + 0.14 * Math.cos(6 * a));
          ctx.fillText(
            ringCh,
            (heartMorphPivotX + Math.cos(a) * rad) | 0,
            (heartMorphPivotY + Math.sin(a) * rad) | 0
          );
        }
      }
    }

    const preSwell = Math.sin(clamp01(globalU / 0.24) * Math.PI) * 0.032;
    const count = morphParticles.length;
    let activeBucketCount = 0;
    let fadeCount = 0;

    for (let i = 0; i < count; i++) {
      const p = morphParticles[i];

      const liveChNow = morphPandaChars[p.pandaIdx];
      if (liveChNow !== undefined && liveChNow !== ' ') {
        p.liveCh = liveChNow;
        p.liveR = morphPandaR[p.pandaIdx];
        p.liveG = morphPandaG[p.pandaIdx];
        p.liveB = morphPandaB[p.pandaIdx];
      }

      const localRaw = (globalU - p.delay) / (1 - p.delay);
      let x;
      let y;
      let r;
      let g;
      let b;
      let ch;

      if (localRaw <= 0) {
        x = (p.sx + (p.sx - heartMorphPivotX) * preSwell) | 0;
        y = (p.sy + (p.sy - heartMorphPivotY) * preSwell) | 0;
        r = p.sr;
        g = p.sg;
        b = p.sb;
        ch = p.sCh;
      } else {
        const u = localRaw >= 1 ? 1 : easeInOutCubic(localRaw);
        const invU = 1 - u;

        x = (invU * invU * p.sx + 2 * invU * u * p.cx + u * u * p.tx) | 0;
        y = (invU * invU * p.sy + 2 * invU * u * p.cy + u * u * p.ty) | 0;

        const colorT = smoothstep(0.14, 0.86, u);
        const shimmer = Math.pow(Math.sin(Math.PI * u), 1.35) * 56;
        r = Math.min(255, (lerp(p.sr, p.liveR, colorT) + shimmer * 0.72) | 0);
        g = Math.min(255, (lerp(p.sg, p.liveG, colorT) + shimmer * 0.85) | 0);
        b = Math.min(255, (lerp(p.sb, p.liveB, colorT) + shimmer) | 0);

        if (u <= 0.36) {
          ch = p.sCh;
        } else if (u < 0.62) {
          ch = HEART_ALCHEMY_GLYPHS[Math.floor(p.seed * 19 + u * 12) % HEART_ALCHEMY_GLYPHS.length];
        } else {
          ch = p.liveCh;
        }

        if (p.fadeOutDuplicate && u > 0.78) {
          const alpha = 1 - smoothstep(0.78, 1, u);
          if (alpha <= 0.04) continue;
          morphX[i] = x;
          morphY[i] = y;
          morphCh[i] = ch;
          morphFadeIdx[fadeCount] = i;
          morphFadeAlpha[fadeCount] = Math.round(alpha * 20) * 0.05;
          morphNext[i] = getCachedRgb5(r, g, b);
          fadeCount++;
          continue;
        }
      }

      morphX[i] = x;
      morphY[i] = y;
      morphCh[i] = ch;

      const key = getCachedRgb5(r, g, b);
      const head = morphBucketHead[key];
      if (head === -1) {
        morphActiveBuckets[activeBucketCount++] = key;
      }
      morphNext[i] = head;
      morphBucketHead[key] = i;
    }

    flushMorphBuckets(count, activeBucketCount, fadeCount);

    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      enterPandaScene(true);
    }
  }

  function prepareCounterMorph() {
    if (layout.mode !== 'panda') return false;
    if (offscreen.width !== layout.cols || offscreen.height !== layout.rows) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
    }
    renderPandaLoop(performance.now(), true, 1, true);

    const pGridW = layout.cols * layout.cellW;
    const pGridH = layout.rows * layout.cellH;
    const srcPivotX = layout.offsetX + pGridW * 0.5;
    const srcPivotY = layout.offsetY + pGridH * 0.5;
    const srcList = collectSortedCells(layout, colorR, colorG, colorB, charBuffer, srcPivotX, srcPivotY);
    if (srcList.length === 0) return false;

    const counterLayout = buildLayoutForMode('counter');
    const cTotal = counterLayout.cols * counterLayout.rows;
    morphCounterLayout = counterLayout;
    if (morphCounterLum.length !== cTotal) {
      morphCounterLum = new Float32Array(cTotal);
      morphCounterR = new Uint8ClampedArray(cTotal);
      morphCounterG = new Uint8ClampedArray(cTotal);
      morphCounterB = new Uint8ClampedArray(cTotal);
      morphCounterChars = new Array(cTotal).fill(' ');
    }
    lastMorphCounterSec = -1;
    sampleLiveMorphCounter(true);

    const cGridW = counterLayout.cols * counterLayout.cellW;
    const cGridH = counterLayout.rows * counterLayout.cellH;
    const dstPivotX = counterLayout.offsetX + cGridW * 0.5;
    const dstPivotY = counterLayout.offsetY + cGridH * 0.5;
    const dstList = collectSortedCells(counterLayout, morphCounterR, morphCounterG, morphCounterB, morphCounterChars, dstPivotX, dstPivotY);
    if (dstList.length === 0) {
      offscreen.width = layout.cols;
      offscreen.height = layout.rows;
      return false;
    }

    morphStartFontSize = layout.fontSize;
    morphEndFontSize = counterLayout.fontSize;
    morphDurationMs = HEART_MORPH_DURATION_MS;
    heartMorphPivotX = (srcPivotX + dstPivotX) * 0.5;
    heartMorphPivotY = (srcPivotY + dstPivotY) * 0.5;

    const minFs = Math.round(Math.min(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    const maxFs = Math.round(Math.max(morphStartFontSize, morphEndFontSize) * 2) * 0.5;
    warmFontRange(minFs, maxFs, ' .,:;-=+*#%@/|\\0123456789:');
    resetMorphBuckets();

    let maxSrcDist = 1;
    for (let i = 0; i < srcList.length; i++) {
      if (srcList[i].dist > maxSrcDist) maxSrcDist = srcList[i].dist;
    }
    heartMorphMaxDist = maxSrcDist;

    const rawTotalPairs = Math.max(srcList.length, dstList.length);
    const totalPairs = IS_MOBILE_VIEW && rawTotalPairs > 2200 ? 2200 : rawTotalPairs;
    const particles = new Array(totalPairs);

    let lastDstIdx = -1;
    for (let i = 0; i < totalPairs; i++) {
      const sIdx = Math.floor((i * srcList.length) / totalPairs);
      const dIdx = Math.floor((i * dstList.length) / totalPairs);
      const s = srcList[sIdx];
      const d = dstList[dIdx];
      const isExtra = dIdx === lastDstIdx;
      lastDstIdx = dIdx;

      const rx = s.x - srcPivotX;
      const ry = s.y - srcPivotY;
      const rDist = Math.hypot(rx, ry) || 1;
      const radUx = rx / rDist;
      const radUy = ry / rDist;
      const tanUx = -radUy;
      const tanUy = radUx;
      const rNorm = clamp01(s.dist / maxSrcDist);

      const radialLift = 12 + rNorm * 24 + (s.seed - 0.5) * 16;
      const swirlDir = (i & 1) === 0 ? 1 : -0.7;
      const swirlMag = (18 + s.seed * 22) * swirlDir;
      const midX = (s.x + d.x) * 0.5 + radUx * radialLift + tanUx * swirlMag;
      const midY = (s.y + d.y) * 0.5 + radUy * radialLift + tanUy * swirlMag - 8;

      particles[i] = {
        counterIdx: d.cellIdx,
        sx: s.x,
        sy: s.y,
        cx: midX,
        cy: midY,
        tx: d.x,
        ty: d.y,
        sr: s.r,
        sg: s.g,
        sb: s.b,
        sCh: s.ch,
        liveR: d.r,
        liveG: d.g,
        liveB: d.b,
        liveCh: d.ch,
        delay: rNorm * 0.18 + s.seed * 0.08,
        seed: s.seed,
        fadeOutDuplicate: isExtra,
      };
    }

    morphParticles = particles;
    if (morphNext.length < totalPairs) {
      morphNext = new Int32Array(totalPairs);
      morphActiveBuckets = new Int32Array(totalPairs);
      morphX = new Int16Array(totalPairs);
      morphY = new Int16Array(totalPairs);
      morphCh = new Array(totalPairs);
      morphFadeIdx = new Int32Array(totalPairs);
      morphFadeAlpha = new Float32Array(totalPairs);
    }
    morphPrepared = true;
    morphStartMs = performance.now();
    return true;
  }

  function renderCounterMorph(nowMs) {
    const wallNow = performance.now();
    if (!morphPrepared && !prepareCounterMorph()) {
      if (wallNow - morphWaitStartMs > 2200) {
        enterCounterScene();
        return;
      }
      renderPandaLoop(wallNow, false, 1);
      return;
    }

    const hardMaxMs = (morphDurationMs || HEART_MORPH_DURATION_MS) + 2600;
    const elapsed = wallNow - morphStartMs;
    const globalU = (morphWaitStartMs > 0 && wallNow - morphWaitStartMs > hardMaxMs)
      ? 1
      : clamp01(elapsed / morphDurationMs);
    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      resetMorphBuckets();
      enterCounterScene();
      return;
    }

    sampleLiveMorphCounter(false);

    const rawFontSize = lerp(morphStartFontSize, morphEndFontSize, easeInOutCubic(globalU));
    const curFontSize = quantizeMorphFontSize(rawFontSize);

    ctx.fillStyle = '#000000';
    ctx.fillRect(0, 0, layout.viewW, layout.viewH);

    ctx.font = `600 ${curFontSize}px ${FONT_FAMILY}`;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left';

    // Onda expansiva rosado-dorada en símbolos ASCII al armar el contador en vivo
    if (globalU > 0.02 && globalU < 0.62) {
      const ringU = clamp01((globalU - 0.02) / 0.6);
      const ringEase = 1 - Math.pow(1 - ringU, 3);
      const ringFade = Math.sin(ringU * Math.PI) * (1 - ringU * 0.45);
      if (ringFade > 0.02) {
        const scale = (heartMorphMaxDist / 16) * lerp(0.28, 1.5, ringEase);
        const ringCh = ringU < 0.25 ? '*' : ringU < 0.55 ? '+' : ':';
        ctx.globalAlpha = 1;
        ctx.fillStyle = getCachedRgb((255 * ringFade) | 0, (190 * ringFade) | 0, (205 * ringFade) | 0);
        const steps = 56;
        for (let k = 0; k < steps; k++) {
          const a = (k / steps) * Math.PI * 2;
          const sinA = Math.sin(a);
          const hx = 16 * sinA * sinA * sinA;
          const hy = -(13 * Math.cos(a) - 5 * Math.cos(2 * a) - 2 * Math.cos(3 * a) - Math.cos(4 * a));
          ctx.fillText(ringCh, (heartMorphPivotX + hx * scale) | 0, (heartMorphPivotY + hy * scale) | 0);
        }
      }
    }

    const preSwell = Math.sin(clamp01(globalU / 0.24) * Math.PI) * 0.032;
    const count = morphParticles.length;
    let activeBucketCount = 0;
    let fadeCount = 0;

    for (let i = 0; i < count; i++) {
      const p = morphParticles[i];

      const liveChNow = morphCounterChars[p.counterIdx];
      if (liveChNow !== undefined && liveChNow !== ' ') {
        p.liveCh = liveChNow;
        p.liveR = morphCounterR[p.counterIdx];
        p.liveG = morphCounterG[p.counterIdx];
        p.liveB = morphCounterB[p.counterIdx];
      }

      const localRaw = (globalU - p.delay) / (1 - p.delay);
      let x;
      let y;
      let r;
      let g;
      let b;
      let ch;

      if (localRaw <= 0) {
        x = (p.sx + (p.sx - heartMorphPivotX) * preSwell) | 0;
        y = (p.sy + (p.sy - heartMorphPivotY) * preSwell) | 0;
        r = p.sr;
        g = p.sg;
        b = p.sb;
        ch = p.sCh;
      } else {
        const u = localRaw >= 1 ? 1 : easeInOutCubic(localRaw);
        const invU = 1 - u;

        x = (invU * invU * p.sx + 2 * invU * u * p.cx + u * u * p.tx) | 0;
        y = (invU * invU * p.sy + 2 * invU * u * p.cy + u * u * p.ty) | 0;

        const colorT = smoothstep(0.14, 0.86, u);
        const shimmer = Math.pow(Math.sin(Math.PI * u), 1.35) * 56;
        r = Math.min(255, (lerp(p.sr, p.liveR, colorT) + shimmer) | 0);
        g = Math.min(255, (lerp(p.sg, p.liveG, colorT) + shimmer * 0.72) | 0);
        b = Math.min(255, (lerp(p.sb, p.liveB, colorT) + shimmer * 0.8) | 0);

        if (u <= 0.36) {
          ch = p.sCh;
        } else if (u < 0.62) {
          ch = HEART_ALCHEMY_GLYPHS[Math.floor(p.seed * 19 + u * 12) % HEART_ALCHEMY_GLYPHS.length];
        } else {
          ch = p.liveCh;
        }

        if (p.fadeOutDuplicate && u > 0.78) {
          const alpha = 1 - smoothstep(0.78, 1, u);
          if (alpha <= 0.04) continue;
          morphX[i] = x;
          morphY[i] = y;
          morphCh[i] = ch;
          morphFadeIdx[fadeCount] = i;
          morphFadeAlpha[fadeCount] = Math.round(alpha * 20) * 0.05;
          morphNext[i] = getCachedRgb5(r, g, b);
          fadeCount++;
          continue;
        }
      }

      morphX[i] = x;
      morphY[i] = y;
      morphCh[i] = ch;

      const key = getCachedRgb5(r, g, b);
      const head = morphBucketHead[key];
      if (head === -1) {
        morphActiveBuckets[activeBucketCount++] = key;
      }
      morphNext[i] = head;
      morphBucketHead[key] = i;
    }

    flushMorphBuckets(count, activeBucketCount, fadeCount);

    if (globalU >= 1) {
      morphParticles = [];
      morphPrepared = false;
      enterCounterScene();
    }
  }

  function showEnterButton() {
    buttonShown = true;
    enterWrap.classList.remove('is-dismissing');
    enterWrap.setAttribute('aria-hidden', 'false');
    enterWrap.classList.add('is-visible');
    enterBtn.removeAttribute('tabindex');
  }

  function hideEnterButton() {
    enterWrap.classList.remove('is-visible');
    enterWrap.classList.add('is-dismissing');
    enterWrap.setAttribute('aria-hidden', 'true');
    enterBtn.setAttribute('tabindex', '-1');
  }

  function showBackButton() {
    backBtn.setAttribute('aria-hidden', 'false');
    backBtn.removeAttribute('tabindex');
    backBtn.classList.add('is-visible');
  }

  function hideBackButton() {
    backBtn.classList.remove('is-visible');
    backBtn.setAttribute('aria-hidden', 'true');
    backBtn.setAttribute('tabindex', '-1');
  }

  function showActionHint(text) {
    actionPrompt.textContent = text;
    actionPrompt.setAttribute('aria-hidden', 'false');
    actionPrompt.classList.add('is-visible');
    stage.classList.add('is-draggable');
  }

  function hideActionHintOnly() {
    actionPrompt.classList.remove('is-visible');
    actionPrompt.setAttribute('aria-hidden', 'true');
  }

  function hideActionHint() {
    hideActionHintOnly();
    stage.classList.remove('is-draggable', 'is-dragging');
  }

  function activateLoopVideo(nowMs) {
    if (phase !== 'bloom') return;
    phase = 'loop';
    if (IS_MOBILE_MEDIA) {
      releaseVideoElement(video);
      revokeBlobFor('video.mp4');
    } else {
      video.pause();
    }
    if (!loopStartWallMs) loopStartWallMs = nowMs || performance.now();
    if (IS_MOBILE_MEDIA && loopFrameCache.ready) {
      releaseVideoElement(loopVideo);
      revokeBlobFor('roses-loop.mp4');
    } else if (loopVideo.paused) {
      ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', true);
    }
    showEnterButton();
  }

  function enterRosesLoopFromBack() {
    phase = 'loop';
    reset3DTilt();
    updateLayout('roses');
    if ((!IS_MOBILE_MEDIA || !loopFrameCache.ready) && loopVideo.paused) {
      ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', false);
    }
    renderRosesLoop(performance.now(), true);
    hideBackButton();
    hideActionHint();
    showEnterButton();
  }

  function enterEnvelopeReadyState(startProgress) {
    phase = 'envelope_ready';
    activeScrubType = 'open';
    isAnimatingScrub = false;
    window.clearTimeout(finishScrubFailsafeTimer);
    if (gsapApi) gsapApi.killTweensOf(scrubState);
    scrubState.progress = typeof startProgress === 'number' ? startProgress : 0;
    dragTargetProgress = scrubState.progress;
    window.clearTimeout(wheelIdleTimer);
    scrubUnlockAtMs = performance.now() + 350;

    updateLayout('envelope');
    if (scrubState.progress === 0 && envTargetCache && envTargetCache.envLayout.cols === layout.cols && envTargetCache.envLayout.rows === layout.rows) {
      drawAsciiBuffers(layout, envTargetCache.r, envTargetCache.g, envTargetCache.b, envTargetCache.chars);
      lastScrubDrawKey = `open|${layout.cols}x${layout.rows}|0`;
    } else {
      needsStaticRedraw = !renderScrubFrame('open', scrubState.progress, true);
    }

    reset3DTilt();
    showBackButton();
    showActionHint('Desliza para abrir');
  }

  function enterEnvelopeOpenedReadyState() {
    phase = 'envelope_opened_ready';
    activeScrubType = 'slide';
    isAnimatingScrub = false;
    window.clearTimeout(finishScrubFailsafeTimer);
    if (gsapApi) gsapApi.killTweensOf(scrubState);
    scrubState.progress = 0;
    dragTargetProgress = 0;
    window.clearTimeout(wheelIdleTimer);
    scrubUnlockAtMs = performance.now() + 450;

    updateLayout('envelope');
    needsStaticRedraw = !renderScrubFrame('slide', 0, true);

    reset3DTilt();
    showBackButton();
    showActionHint('Desliza para ver el contenido');
  }

  let puzzleGeom = null;
  let dedicationRevealTimer = null;
  const heartRevealState = { light: 1 };
  const puzzlePosState = { pieceCx: 0, pieceCy: 0, pieceW: 0, pieceH: 0 };
  const puzzleAnimState = { swapProgress: 0, outlineReveal: 0, proximity: 0, brightness: 1 };
  const puzzleState = {
    dragging: false,
    locked: false,
    hasGrabbed: false,
    pointerId: null,
    grabOffsetX: 0,
    grabOffsetY: 0,
  };

  function computePuzzleGeometry() {
    const envLayout = buildLayoutForMode('envelope');
    const heartLayout = buildLayoutForMode('heart');
    const viewW = layout.viewW || stage.clientWidth || window.innerWidth || 1280;
    const viewH = layout.viewH || stage.clientHeight || window.innerHeight || 720;

    // 1. Posición y escala exactas del corazón rojo en el último fotograma de envelope-slide.mp4
    const envW = envLayout.cols * envLayout.cellW;
    const envH = envLayout.rows * envLayout.cellH;
    const envRect = {
      x: envLayout.offsetX,
      y: envLayout.offsetY,
      w: envW,
      h: envH,
    };

    const startW = (PIECE_ALPHA_CROP.w / ENVELOPE_CROP.w) * envW;
    const startH = (PIECE_ALPHA_CROP.h / ENVELOPE_CROP.h) * envH;
    const startX = envLayout.offsetX + ((PIECE_ALPHA_CROP.x - ENVELOPE_CROP.x) / ENVELOPE_CROP.w) * envW;
    const startY = envLayout.offsetY + ((PIECE_ALPHA_CROP.y - ENVELOPE_CROP.y) / ENVELOPE_CROP.h) * envH;
    const startCx = startX + startW * 0.5;
    const startCy = startY + startH * 0.5;

    // 2. Ubicación exacta en la izquierda donde aparecerá el corazón realista palpitando (heart-loop.mp4)
    const heartGridW = heartLayout.cols * heartLayout.cellW;
    const heartGridH = heartLayout.rows * heartLayout.cellH;
    const relHeartCx = (0.326 - HEART_CROP.x) / HEART_CROP.w;
    const relHeartCy = (0.494 - HEART_CROP.y) / HEART_CROP.h;
    const slotCx = heartLayout.offsetX + relHeartCx * heartGridW;
    const slotCy = heartLayout.offsetY + relHeartCy * heartGridH + heartGridH * 0.03;

    const realHeartSpanW = ((0.471 - 0.181) / HEART_CROP.w) * heartGridW;
    const pieceAspect = startW / (startH || 1);
    const slotInnerW = Math.max(80, Math.min(startW, realHeartSpanW * 0.9));
    const slotInnerH = slotInnerW / pieceAspect;

    const outlineW = slotInnerW * (OUTLINE_ALPHA_CROP.w / PIECE_ALPHA_CROP.w);
    const outlineH = slotInnerH * (OUTLINE_ALPHA_CROP.h / PIECE_ALPHA_CROP.h);

    // 3. Posición de reposo en la derecha tras el deslizamiento sutil inicial (sin tapar la silueta)
    const restW = Math.max(80, Math.min(startW * 0.94, slotInnerW * 1.04));
    const restH = restW / pieceAspect;
    const slotRightEdge = slotCx + outlineW * 0.5;
    const minRestCx = slotRightEdge + restW * 0.54;
    const maxRestCx = Math.max(minRestCx, viewW - restW * 0.56);
    const restCx = Math.max(minRestCx, Math.min(maxRestCx, (slotRightEdge + viewW) * 0.5));
    const restCy = viewH * 0.48;

    return {
      envRect,
      startCx,
      startCy,
      startW,
      startH,
      restCx,
      restCy,
      restW,
      restH,
      slotCx,
      slotCy,
      slotInnerW,
      slotInnerH,
      outlineW,
      outlineH,
      snapRadius: Math.max(outlineW, outlineH) * 0.45,
      viewW,
      viewH,
    };
  }

  function drawFallbackHeartPath(targetCtx, cx, cy, w, h) {
    const hw = w * 0.5;
    const hh = h * 0.5;
    const topDipY = cy - hh * 0.34;
    targetCtx.beginPath();
    targetCtx.moveTo(cx, topDipY);
    targetCtx.bezierCurveTo(cx - hw * 0.14, cy - hh * 0.98, cx - hw * 1.06, cy - hh * 0.86, cx - hw * 0.98, cy - hh * 0.12);
    targetCtx.bezierCurveTo(cx - hw * 0.92, cy + hh * 0.44, cx - hw * 0.32, cy + hh * 0.78, cx, cy + hh * 0.96);
    targetCtx.bezierCurveTo(cx + hw * 0.32, cy + hh * 0.78, cx + hw * 0.92, cy + hh * 0.44, cx + hw * 0.98, cy - hh * 0.12);
    targetCtx.bezierCurveTo(cx + hw * 1.06, cy - hh * 0.86, cx + hw * 0.14, cy - hh * 0.98, cx, topDipY);
    targetCtx.closePath();
  }

  function renderHeartPuzzle(nowMs, forMorphCapture) {
    if ((!forMorphCapture && phase !== 'heart_puzzle') || !puzzleGeom) return;
    const { cols, rows, cellW, cellH, offsetX, offsetY, viewW, viewH } = layout;
    if (cols === 0 || rows === 0) return;

    const light = clamp01(puzzleAnimState.brightness);
    if (light <= 0.008) {
      ctx.fillStyle = '#000000';
      ctx.fillRect(0, 0, viewW, viewH);
      return;
    }

    const t = nowMs * 0.001;
    offCtx.globalCompositeOperation = 'source-over';
    offCtx.globalAlpha = 1;
    offCtx.fillStyle = '#000000';
    offCtx.fillRect(0, 0, cols, rows);

    // Intercambio sutil del último frame del video al PNG recortado (desvanece motitas externas sin salto)
    const swapT = clamp01(puzzleAnimState.swapProgress);
    if (swapT < 0.995) {
      const envRect = puzzleGeom.envRect;
      const envGx = (envRect.x - offsetX) / cellW;
      const envGy = (envRect.y - offsetY) / cellH;
      const envGw = envRect.w / cellW;
      const envGh = envRect.h / cellH;
      const lastIdx = SCRUB_FRAME_COUNT - 1;

      offCtx.globalAlpha = 1 - swapT;
      if (!drawCachedFrame(offCtx, frameCaches.slide, lastIdx, envGx, envGy, envGw, envGh) && envelopeSlideVideo.readyState >= 2) {
        const vw = envelopeSlideVideo.videoWidth || 16;
        const vh = envelopeSlideVideo.videoHeight || 9;
        offCtx.drawImage(
          envelopeSlideVideo,
          ENVELOPE_CROP.x * vw,
          ENVELOPE_CROP.y * vh,
          ENVELOPE_CROP.w * vw,
          ENVELOPE_CROP.h * vh,
          envGx,
          envGy,
          envGw,
          envGh
        );
      }
      offCtx.globalAlpha = 1;
    }

    // Silueta blanca animada en la posición del corazón realista
    const reveal = clamp01(puzzleAnimState.outlineReveal);
    if (outlineBoostCanvas && reveal > 0.01) {
      const prox = clamp01(puzzleAnimState.proximity);
      const breath = puzzleState.locked ? 1 : 1 + Math.sin(t * 2.2) * 0.013 + prox * 0.025;
      const curOW = (puzzleGeom.outlineW * breath) / cellW;
      const curOH = (puzzleGeom.outlineH * breath) / cellH;
      const curOX = (puzzleGeom.slotCx - offsetX) / cellW - curOW * 0.5;
      const curOY = (puzzleGeom.slotCy - offsetY) / cellH - curOH * 0.5;

      const gx0 = Math.max(0, Math.floor(curOX) - 1);
      const gy0 = Math.max(0, Math.floor(curOY) - 1);
      const gx1 = Math.min(cols, Math.ceil(curOX + curOW) + 1);
      const gy1 = Math.min(rows, Math.ceil(curOY + curOH) + 1);
      const gw = gx1 - gx0;
      const gh = gy1 - gy0;

      if (gw > 0 && gh > 0) {
        if (outlineWorkCanvas.width !== gw || outlineWorkCanvas.height !== gh) {
          outlineWorkCanvas.width = gw;
          outlineWorkCanvas.height = gh;
        }
        outlineWorkCtx.clearRect(0, 0, gw, gh);
        outlineWorkCtx.drawImage(outlineBoostCanvas, curOX - gx0, curOY - gy0, curOW, curOH);

        const imgData = outlineWorkCtx.getImageData(0, 0, gw, gh);
        const px = imgData.data;
        const cxLocal = (puzzleGeom.slotCx - offsetX) / cellW - gx0;
        const cyLocal = (puzzleGeom.slotCy - offsetY) / cellH - gy0;

        for (let py = 0; py < gh; py++) {
          const dy = py - cyLocal;
          const rowOff = py * gw;
          for (let pxX = 0; pxX < gw; pxX++) {
            const p = (rowOff + pxX) * 4;
            if (px[p + 3] < 16) continue;

            const dx = pxX - cxLocal;
            const angleNorm = Math.atan2(Math.abs(dx), -dy) / Math.PI;
            const drawVis = reveal >= 0.999 ? 1 : smoothstep(angleNorm - 0.14, angleNorm + 0.02, reveal);
            if (drawVis <= 0.01) {
              px[p] = 0;
              px[p + 1] = 0;
              px[p + 2] = 0;
              px[p + 3] = 0;
              continue;
            }

            const orbitAngle = Math.atan2(dy, dx);
            const wave = 0.5 + 0.5 * Math.cos(orbitAngle - t * 2.5);
            const pulse = 0.72 + 0.28 * wave + prox * 0.24;
            const mult = drawVis * pulse;
            const tintG = lerp(0.95, 0.78, prox) + wave * 0.04;
            const tintB = lerp(0.98, 0.84, prox) + wave * 0.05;

            px[p] = Math.min(255, (px[p] * mult) | 0);
            px[p + 1] = Math.min(255, (px[p + 1] * tintG * mult) | 0);
            px[p + 2] = Math.min(255, (px[p + 2] * tintB * mult) | 0);
            px[p + 3] = Math.min(255, (px[p + 3] * drawVis) | 0);
          }
        }
        outlineWorkCtx.putImageData(imgData, 0, 0);
        offCtx.globalCompositeOperation = 'lighter';
        offCtx.globalAlpha = 1;
        offCtx.drawImage(outlineWorkCanvas, gx0, gy0);
        offCtx.globalCompositeOperation = 'source-over';
      }
    } else if (reveal > 0.01) {
      const prox = clamp01(puzzleAnimState.proximity);
      const breath = puzzleState.locked ? 1 : 1 + Math.sin(t * 2.2) * 0.013 + prox * 0.025;
      const curOW = (puzzleGeom.outlineW * breath) / cellW;
      const curOH = (puzzleGeom.outlineH * breath) / cellH;
      const cxGrid = (puzzleGeom.slotCx - offsetX) / cellW;
      const cyGrid = (puzzleGeom.slotCy - offsetY) / cellH;
      offCtx.save();
      drawFallbackHeartPath(offCtx, cxGrid, cyGrid, curOW * 0.82, curOH * 0.82);
      offCtx.strokeStyle = `rgba(255, 228, 236, ${(0.82 * reveal).toFixed(2)})`;
      offCtx.lineWidth = Math.max(1.5, Math.min(curOW, curOH) * 0.08);
      offCtx.stroke();
      offCtx.restore();
    }

    // Pieza del corazón rojo pintado (PNG sin fondo) encima o respaldo vectorial si no cargó la imagen
    const floatAmp = !puzzleState.dragging && !puzzleState.locked && swapT > 0.35
      ? Math.sin(t * 2.0) * 3.5 * clamp01((swapT - 0.35) / 0.65)
      : 0;
    const dragScale = puzzleState.dragging ? 1.04 : 1.0;
    const pw = (puzzlePosState.pieceW * dragScale) / cellW;
    const ph = (puzzlePosState.pieceH * dragScale) / cellH;
    const pxGrid = (puzzlePosState.pieceCx - offsetX) / cellW - pw * 0.5;
    const pyGrid = (puzzlePosState.pieceCy + floatAmp - offsetY) / cellH - ph * 0.5;

    if (heartPieceReady && heartPieceImg.naturalWidth > 0) {
      const nw = heartPieceImg.naturalWidth;
      const nh = heartPieceImg.naturalHeight;
      offCtx.drawImage(
        heartPieceImg,
        PIECE_ALPHA_CROP.x * nw,
        PIECE_ALPHA_CROP.y * nh,
        PIECE_ALPHA_CROP.w * nw,
        PIECE_ALPHA_CROP.h * nh,
        pxGrid,
        pyGrid,
        pw,
        ph
      );
    } else if (pw > 1 && ph > 1) {
      offCtx.save();
      drawFallbackHeartPath(offCtx, pxGrid + pw * 0.5, pyGrid + ph * 0.5, pw * 0.86, ph * 0.86);
      const grad = offCtx.createRadialGradient(
        pxGrid + pw * 0.38,
        pyGrid + ph * 0.36,
        Math.max(1, pw * 0.08),
        pxGrid + pw * 0.5,
        pyGrid + ph * 0.5,
        Math.max(2, pw * 0.65)
      );
      grad.addColorStop(0, '#ff6a7b');
      grad.addColorStop(0.55, '#d91d3a');
      grad.addColorStop(1, '#78091b');
      offCtx.fillStyle = grad;
      offCtx.fill();
      offCtx.restore();
    }

    computeAsciiFromOffscreen(layout, lumBuffer, colorR, colorG, colorB, charBuffer);
    if (!forMorphCapture) {
      drawAsciiBuffers(layout, colorR, colorG, colorB, charBuffer, light);
    }
  }

  const BOUQUET_DEDICATION_LINES = [
    { text: 'Tú más que nadie conoces este ramo, y sí, es el mismo ramo que te regalé a las 12:36 ese 20 de mayo de 2026, pero ahora inmortalizado por siempre y para siempre.', accent: false },
    { text: 'A pesar de que ese ramo de flores se marchitó un tiempo después, lo que diferencia a ese ramo es que fue el culpable del comienzo de nuestro amor y nuestro camino como novios.', accent: false },
    { text: 'Ese ramo se marchita, nuestro amor dura por siempre y cada vez florece más que nunca.', accent: false },
    { text: 'Lo más bonito de eso es que no solo se quedará como un recuerdo nuestro amor, sino que será infinito; no solo por nuestras acciones que serán recordadas como una hermosa muestra del amor de verdad, también será infinito porque este mismo sitio estará público hoy, mañana y siempre.', accent: false },
    { text: 'Quizás no para que nosotros lo visitemos, sino para que quienes dudan del amor verdadero lo vean con sus propios ojos y nuestra descendencia lo vea siempre, incluso cuando ya no estemos.', accent: false },
    { text: 'Ahora sí, puedes seguir clicando el mismo ramo que comenzó todo...', accent: true },
  ];

  const PANDA_DEDICATION_LINES = [
    { text: 'Nuestro querido SIX SEVENSITO, el primer regalo que te di cuando ni siquiera éramos novios para tu cumpleaños, y cómo olvidarlo para este momento.', accent: false },
    { text: 'No ha sido el último regalo, pero sí el primero, y recuerdo perfectamente cómo te lo dejé como sorpresa para ti y estaba algo nervioso por dártelo.', accent: false },
    { text: 'Es el primero de muchos después e incontables que siguen, pero significa muchísimo, ya que es el que demostró que quería algo contigo y los dos lo teníamos muy claro eso.', accent: false },
    { text: 'Y ahora te puedo decir lo que te quería decir en ese momento: Te amo mi vida hermosa.', accent: true },
  ];

  const COUNTER_DEDICATION_LINES = [
    { text: 'Este es el tiempo que nos llevamos amando en vivo desde nuestro primer beso, que fue el que comenzó todo y nos hizo dar el paso a ser mucho más que mejores amigos.', accent: false },
    { text: 'Seguirá subiendo infinitamente, tal cual como nuestro amor.', accent: false },
    { text: 'El día 20 de este mes de diciembre de 2026 se desbloqueará el otro clic para que puedas seguir viendo lo mucho que ha avanzado nuestro amor.', accent: false },
    { text: 'Por ahora tomaré un gran descanso.', accent: false },
    { text: 'TE AMO MI VIDA.', accent: true },
  ];

  let heartDedicationBackup = null;
  let dedicationWords = [];

  function setDedicationMessage(items) {
    if (!heartDedicationBackup) {
      heartDedicationBackup = dedicationLines.map((el) => ({
        text: (el.textContent || '').trim(),
        accent: el.classList.contains('dedication-accent'),
      }));
    }
    dedicationPanel.innerHTML = '';
    dedicationWords = [];
    items.forEach((item) => {
      const p = document.createElement('p');
      p.className = item.accent ? 'dedication-line dedication-accent' : 'dedication-line';
      p.textContent = item.text;
      dedicationPanel.appendChild(p);
    });
    dedicationLines.length = 0;
    Array.from(dedicationPanel.querySelectorAll('.dedication-line')).forEach((el) => dedicationLines.push(el));
  }

  function initDedicationWords() {
    if (dedicationWords.length > 0) return dedicationWords;
    dedicationLines.forEach((lineEl) => {
      const text = (lineEl.textContent || '').trim();
      if (!text) return;
      const words = text.split(/\s+/);
      lineEl.textContent = '';
      words.forEach((word, idx) => {
        const span = document.createElement('span');
        span.className = 'dedication-word';
        span.textContent = word;
        lineEl.appendChild(span);
        dedicationWords.push(span);
        if (idx < words.length - 1) {
          lineEl.appendChild(document.createTextNode(' '));
        }
      });
    });
    return dedicationWords;
  }

  function showDedicationText() {
    dedicationPanel.setAttribute('aria-hidden', 'false');
    dedicationPanel.classList.add('is-visible');

    // En móvil anima las 4-6 líneas (0 spans con filter:blur -> evita cuelgue del compositor GPU en Android/iOS)
    if (IS_MOBILE_VIEW) {
      if (gsapApi && dedicationLines.length > 0) {
        gsapApi.killTweensOf(dedicationLines);
        gsapApi.fromTo(
          dedicationLines,
          { opacity: 0, y: 10 },
          {
            opacity: 1,
            y: 0,
            duration: 0.52,
            stagger: 0.16,
            ease: 'power2.out',
            clearProps: 'transform',
          }
        );
      } else {
        dedicationLines.forEach((el) => {
          el.style.opacity = '1';
          el.style.transform = '';
        });
      }
      return;
    }

    const words = initDedicationWords();
    if (gsapApi) {
      gsapApi.killTweensOf(words);
      gsapApi.fromTo(
        words,
        { opacity: 0, y: 8 },
        {
          opacity: 1,
          y: 0,
          duration: 0.42,
          stagger: 0.042,
          ease: 'power2.out',
          clearProps: 'transform',
        }
      );
    } else {
      words.forEach((el) => {
        el.style.opacity = '1';
        el.style.transform = '';
      });
    }
  }

  let dedicationRafId = 0;

  function scheduleDedication(expectedPhase, items) {
    if (dedicationRafId) cancelAnimationFrame(dedicationRafId);
    dedicationRafId = requestAnimationFrame(() => {
      dedicationRafId = 0;
      if (phase !== expectedPhase) return;
      if (items) setDedicationMessage(items);
      showDedicationText();
    });
  }

  function hideDedicationText() {
    window.clearTimeout(dedicationRevealTimer);
    if (dedicationRafId) {
      cancelAnimationFrame(dedicationRafId);
      dedicationRafId = 0;
    }
    if (gsapApi) {
      if (dedicationWords.length > 0) gsapApi.killTweensOf(dedicationWords);
      if (dedicationLines.length > 0) gsapApi.killTweensOf(dedicationLines);
    }
    dedicationPanel.classList.remove('is-visible');
    dedicationPanel.setAttribute('aria-hidden', 'true');
  }

  function enterHeartScene(keepPlaying) {
    phase = 'heart_scene';
    isAnimatingScrub = false;
    window.clearTimeout(dedicationRevealTimer);
    if (gsapApi) {
      gsapApi.killTweensOf(canvas);
      gsapApi.killTweensOf(puzzlePosState);
      gsapApi.killTweensOf(puzzleAnimState);
      gsapApi.killTweensOf(heartRevealState);
      gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
    } else {
      canvas.style.opacity = '1';
    }

    updateLayout('heart');
    if (!heartFrameCache.ready && (!keepPlaying || heartVideo.paused)) {
      if (!keepPlaying) heartStartWallMs = performance.now();
      ensureFallbackVideoPlaying(heartVideo, 'heart-loop.mp4', !keepPlaying);
    }

    heartRevealState.light = 1;
    renderHeartLoop(performance.now(), true, 1);
    showBackButton();
    scheduleDedication('heart_scene', heartDedicationBackup || null);
  }

  function enterBouquetScene(keepPlaying) {
    phase = 'bouquet_scene';
    isAnimatingScrub = false;
    window.clearTimeout(dedicationRevealTimer);
    if (gsapApi) {
      gsapApi.killTweensOf(canvas);
      gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
    } else {
      canvas.style.opacity = '1';
    }

    updateLayout('bouquet');
    if (!bouquetFrameCache.ready && (!keepPlaying || bouquetVideo.paused)) {
      if (IS_MOBILE_MEDIA) releaseVideoElement(heartVideo);
      if (!keepPlaying) bouquetStartWallMs = performance.now();
      ensureFallbackVideoPlaying(bouquetVideo, 'bouquet-loop.mp4', !keepPlaying);
    }

    renderBouquetLoop(performance.now(), true, 1);
    showBackButton();
    scheduleDedication('bouquet_scene', BOUQUET_DEDICATION_LINES);
  }

  function finishMorphToTarget(targetPhase) {
    morphParticles = [];
    morphPrepared = false;
    resetMorphBuckets();
    if (targetPhase === 'heart_morphing') {
      enterHeartScene(true);
    } else if (targetPhase === 'bouquet_morphing') {
      enterBouquetScene(true);
    } else if (targetPhase === 'panda_morphing') {
      enterPandaScene(true);
    } else if (targetPhase === 'counter_morphing') {
      enterCounterScene();
    } else if (targetPhase === 'morphing') {
      if (morphDirection === 'to_envelope') {
        loopVideo.pause();
        enterEnvelopeReadyState();
      } else {
        enterRosesLoopFromBack();
      }
    } else if (targetPhase === 'bloom') {
      activateLoopVideo(performance.now());
    }
  }

  function startSceneMorph(targetPhase, durationMs, prepareFn) {
    hideBackButton();
    hideActionHint();
    hideDedicationText();
    morphPrepared = false;
    morphParticles = [];
    morphDurationMs = durationMs;
    morphWaitStartMs = performance.now();
    try {
      prepareFn();
      phase = targetPhase;
    } catch (_) {
      finishMorphToTarget(targetPhase);
    }
  }

  function startBouquetMorphTransition() {
    if (phase === 'bouquet_morphing' || phase === 'bouquet_scene') return;
    bouquetStartWallMs = performance.now();
    startSceneMorph('bouquet_morphing', HEART_MORPH_DURATION_MS, prepareBouquetMorph);
  }

  function enterPandaScene(keepPlaying) {
    phase = 'panda_scene';
    isAnimatingScrub = false;
    window.clearTimeout(dedicationRevealTimer);
    if (gsapApi) {
      gsapApi.killTweensOf(canvas);
      gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
    } else {
      canvas.style.opacity = '1';
    }

    updateLayout('panda');
    if (!pandaFrameCache.ready && (!keepPlaying || pandaVideo.paused)) {
      if (IS_MOBILE_MEDIA) releaseVideoElement(bouquetVideo);
      if (!keepPlaying) pandaStartWallMs = performance.now();
      ensureFallbackVideoPlaying(pandaVideo, 'panda-loop.mp4', !keepPlaying);
    }

    renderPandaLoop(performance.now(), true, 1);
    showBackButton();
    scheduleDedication('panda_scene', PANDA_DEDICATION_LINES);
  }

  function startPandaMorphTransition() {
    if (phase === 'panda_morphing' || phase === 'panda_scene') return;
    pandaStartWallMs = performance.now();
    startSceneMorph('panda_morphing', HEART_MORPH_DURATION_MS, preparePandaMorph);
  }

  function enterCounterScene() {
    phase = 'counter_scene';
    isAnimatingScrub = false;
    counterMilestoneOpen = false;
    window.clearTimeout(dedicationRevealTimer);
    window.clearTimeout(counterHintTimer);
    if (gsapApi) {
      gsapApi.killTweensOf(canvas);
      gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
    } else {
      canvas.style.opacity = '1';
    }

    updateLayout('counter');
    renderCounterScene(performance.now(), true);
    showBackButton();
    scheduleDedication('counter_scene', COUNTER_DEDICATION_LINES);
  }

  function startCounterMorphTransition() {
    if (phase === 'counter_morphing' || phase === 'counter_scene') return;
    window.clearTimeout(counterHintTimer);
    startSceneMorph('counter_morphing', HEART_MORPH_DURATION_MS, prepareCounterMorph);
  }

  function handleCounterLeftClick() {
    const elapsed = computeCaracasElapsed(Date.now());
    window.clearTimeout(counterHintTimer);

    if (!elapsed.isUnlocked) {
      showActionHint(
        `Se desbloquea el 20 dic 2026 · Faltan ${elapsed.remDays}d ${pad2(elapsed.remHours)}h ${pad2(elapsed.remMinutes)}m`
      );
      counterHintTimer = window.setTimeout(() => {
        if (phase === 'counter_scene') hideActionHint();
      }, 3200);
      return;
    }

    counterMilestoneOpen = !counterMilestoneOpen;
    if (counterMilestoneOpen) {
      const unlockedLines = [
        { text: '¡Llegó el 20 de diciembre de 2026 y nuestro amor sigue creciendo sin límites!', accent: true },
        { text: `Ya son ${elapsed.totalDays} días, ${pad2(elapsed.hours)} horas, ${pad2(elapsed.minutes)} minutos y ${pad2(elapsed.seconds)} segundos (${elapsed.totalHours} horas en total) desde aquel 20 de mayo de 2026 a las 12:36, hora Caracas.`, accent: false },
        { text: 'Cada segundo que suma este reloj a tu lado vale toda la vida entera.', accent: false },
        { text: 'Gracias por seguir caminando conmigo. TE AMO MI VIDA.', accent: true },
      ];
      setDedicationMessage(unlockedLines);
      showDedicationText();
    } else {
      setDedicationMessage(COUNTER_DEDICATION_LINES);
      showDedicationText();
    }
  }

  function startHeartMorphTransition() {
    if (phase === 'heart_morphing' || phase === 'heart_scene') return;
    startSceneMorph('heart_morphing', HEART_MORPH_DURATION_MS, prepareHeartMorph);
  }

  function completeHeartPuzzle() {
    if (phase !== 'heart_puzzle' || puzzleState.locked || !puzzleGeom) return;
    puzzleState.locked = true;
    puzzleState.dragging = false;
    stage.classList.remove('is-dragging', 'is-draggable');
    hideActionHint();

    // TODO: Reproducir aquí el efecto de sonido cuando el corazón encaje en la silueta

    // Arranca heartStartWallMs en el gesto del usuario; solo usa <video> si el Atlas en RAM no está listo
    heartStartWallMs = performance.now();
    if (!heartFrameCache.ready) {
      ensureFallbackVideoPlaying(heartVideo, 'heart-loop.mp4', true);
    }

    if (gsapApi) {
      gsapApi.killTweensOf(puzzlePosState);
      gsapApi.killTweensOf(puzzleAnimState);
      const tl = gsapApi.timeline({
        onComplete: () => {
          if (phase === 'heart_puzzle') {
            startHeartMorphTransition();
          }
        },
      });
      tl.to(puzzlePosState, {
        pieceCx: puzzleGeom.slotCx,
        pieceCy: puzzleGeom.slotCy,
        pieceW: puzzleGeom.slotInnerW,
        pieceH: puzzleGeom.slotInnerH,
        duration: 0.34,
        ease: 'back.out(1.4)',
      }, 0);
      tl.to(puzzleAnimState, {
        proximity: 1,
        duration: 0.28,
        ease: 'power2.out',
      }, 0);
      window.setTimeout(() => {
        if (phase === 'heart_puzzle' && puzzleState.locked) {
          startHeartMorphTransition();
        }
      }, 600);
    } else {
      puzzlePosState.pieceCx = puzzleGeom.slotCx;
      puzzlePosState.pieceCy = puzzleGeom.slotCy;
      puzzlePosState.pieceW = puzzleGeom.slotInnerW;
      puzzlePosState.pieceH = puzzleGeom.slotInnerH;
      puzzleAnimState.proximity = 1;
      startHeartMorphTransition();
    }
  }

  function enterHeartPuzzleState() {
    if (phase === 'heart_puzzle' || phase === 'heart_morphing' || phase === 'heart_scene') return;
    phase = 'heart_puzzle';
    activeScrubType = 'slide';
    isAnimatingScrub = false;
    window.clearTimeout(finishScrubFailsafeTimer);
    window.clearTimeout(wheelIdleTimer);
    if (gsapApi) {
      gsapApi.killTweensOf(scrubState);
      gsapApi.killTweensOf(puzzlePosState);
      gsapApi.killTweensOf(puzzleAnimState);
    }
    scrubState.progress = 1;

    reset3DTilt();
    puzzleGeom = computePuzzleGeometry();
    updateLayout('puzzle');

    puzzleState.dragging = false;
    puzzleState.locked = false;
    puzzleState.hasGrabbed = false;
    puzzleState.pointerId = null;
    puzzleState.grabOffsetX = 0;
    puzzleState.grabOffsetY = 0;

    puzzlePosState.pieceCx = puzzleGeom.startCx;
    puzzlePosState.pieceCy = puzzleGeom.startCy;
    puzzlePosState.pieceW = puzzleGeom.startW;
    puzzlePosState.pieceH = puzzleGeom.startH;

    puzzleAnimState.swapProgress = 0;
    puzzleAnimState.outlineReveal = 0;
    puzzleAnimState.proximity = 0;
    puzzleAnimState.brightness = 1;

    if (gsapApi) {
      gsapApi.to(puzzleAnimState, {
        swapProgress: 1,
        duration: 0.48,
        ease: 'power2.out',
      });
      gsapApi.to(puzzlePosState, {
        pieceCx: puzzleGeom.restCx,
        pieceCy: puzzleGeom.restCy,
        pieceW: puzzleGeom.restW,
        pieceH: puzzleGeom.restH,
        duration: 0.85,
        delay: 0.24,
        ease: 'power2.inOut',
      });
      gsapApi.to(puzzleAnimState, {
        outlineReveal: 1,
        duration: 0.95,
        delay: 0.2,
        ease: 'power2.out',
      });
    } else {
      puzzlePosState.pieceCx = puzzleGeom.restCx;
      puzzlePosState.pieceCy = puzzleGeom.restCy;
      puzzlePosState.pieceW = puzzleGeom.restW;
      puzzlePosState.pieceH = puzzleGeom.restH;
      puzzleAnimState.swapProgress = 1;
      puzzleAnimState.outlineReveal = 1;
    }

    renderHeartPuzzle(performance.now());
    showBackButton();
    showActionHint('Agarra el corazón');
  }

  /* =========================================================
     Controlador GSAP de Scrubbing 3D Frame-by-Frame
     ========================================================= */
  let finishScrubFailsafeTimer = null;

  function finishScrubTo(targetVal, durationSec, easeName, onDone) {
    isAnimatingScrub = true;
    const type = activeScrubType;
    window.clearTimeout(finishScrubFailsafeTimer);

    let completed = false;
    const finalize = () => {
      if (completed) return;
      completed = true;
      window.clearTimeout(finishScrubFailsafeTimer);
      isAnimatingScrub = false;
      if (onDone) onDone();
    };

    if (!gsapApi) {
      scrubState.progress = targetVal;
      renderScrubFrame(type, targetVal, true);
      finalize();
      return;
    }

    gsapApi.killTweensOf(scrubState);
    finishScrubFailsafeTimer = window.setTimeout(() => {
      if (completed) return;
      if (gsapApi) gsapApi.killTweensOf(scrubState);
      scrubState.progress = targetVal;
      renderScrubFrame(type, targetVal, true);
      finalize();
    }, Math.max(450, Math.round(durationSec * 1000) + 380));

    gsapApi.to(scrubState, {
      progress: targetVal,
      duration: durationSec,
      ease: easeName,
      onUpdate: () => {
        renderScrubFrame(type, scrubState.progress, false);
      },
      onComplete: finalize,
    });
  }

  function scrubToTarget(targetProgress) {
    const clamped = clamp01(targetProgress);
    const type = activeScrubType;

    if (clamped > 0.04) {
      hideActionHintOnly();
    } else if (!dragActive) {
      showActionHint(type === 'open' ? 'Desliza para abrir' : 'Desliza para ver el contenido');
    }

    if (!gsapApi) {
      scrubState.progress = clamped;
      renderScrubFrame(type, clamped, false);
      return;
    }

    gsapApi.to(scrubState, {
      progress: clamped,
      duration: 0.06,
      ease: 'power1.out',
      overwrite: true,
      onUpdate: () => {
        renderScrubFrame(type, scrubState.progress, false);
      },
    });
  }

  function settleScrubAfterInput(currentTarget, velPerSec) {
    const type = activeScrubType;
    const shouldComplete = currentTarget >= 0.42 || (currentTarget >= 0.12 && velPerSec > 0.65);

    reset3DTilt();

    if (shouldComplete) {
      hideActionHint();
      const remaining = 1 - scrubState.progress;
      const dur = Math.max(1.2, Math.min(3.0, remaining * 2.8));
      finishScrubTo(1, dur, 'power2.out', () => {
        if (type === 'open') {
          enterEnvelopeOpenedReadyState();
        } else {
          enterHeartPuzzleState();
        }
      });
    } else {
      const dur = Math.max(0.22, Math.min(0.45, scrubState.progress * 0.55 + 0.15));
      finishScrubTo(0, dur, 'power2.out', () => {
        showActionHint(type === 'open' ? 'Desliza para abrir' : 'Desliza para ver el contenido');
      });
    }
  }

  let bloomStartedAtMs = 0;
  let bloomPausedSinceMs = 0;
  let lastBloomTriggerAtMs = 0;
  let lastSceneAdvanceAtMs = 0;

  function updateBloomToLoopTransition(nowMs) {
    if (phase !== 'bloom') {
      return 0;
    }

    const wallNow = performance.now();
    if (!bloomStartedAtMs) bloomStartedAtMs = wallNow;
    if (video.paused) {
      if (!bloomPausedSinceMs) bloomPausedSinceMs = wallNow;
    } else {
      bloomPausedSinceMs = 0;
    }

    const hasDuration = Number.isFinite(video.duration) && video.duration > 0;
    const bloomElapsedMs = wallNow - bloomStartedAtMs;
    const pausedTooLong = bloomPausedSinceMs > 0 && wallNow - bloomPausedSinceMs > 2800;
    const totalTimeoutExceeded = bloomElapsedMs > ((hasDuration ? video.duration : 6.0) + 3.5) * 1000;

    if (pausedTooLong || totalTimeoutExceeded) {
      if (!crossfadeStarted) {
        crossfadeStarted = true;
        crossfadeStartWallMs = wallNow;
        loopStartWallMs = wallNow;
        if (!IS_MOBILE_MEDIA || !loopFrameCache.ready) {
          ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', true);
          loopVideo.playbackRate = 1.0;
        }
        showEnterButton();
      }
      if (totalTimeoutExceeded || wallNow - crossfadeStartWallMs >= CROSSFADE_WINDOW_SEC * 1100) {
        activateLoopVideo(wallNow);
        return 1;
      }
      return clamp01((wallNow - crossfadeStartWallMs) / (CROSSFADE_WINDOW_SEC * 1100));
    }

    if (!hasDuration) {
      return 0;
    }

    const remaining = video.duration - video.currentTime;

    if (!transitionStarted && remaining <= SLOWDOWN_WINDOW_SEC) {
      transitionStarted = true;
      transitionStartWallMs = wallNow;
    }

    if (transitionStarted && !IS_MOBILE_VIEW) {
      const slowElapsed = wallNow - transitionStartWallMs;
      const slowU = Math.min(1, slowElapsed / (SLOWDOWN_WINDOW_SEC * 1150));
      const targetRate = 1 - (1 - MIN_PLAYBACK_RATE) * (0.5 * (1 - Math.cos(Math.PI * slowU)));
      try {
        video.playbackRate = Math.max(MIN_PLAYBACK_RATE, targetRate);
      } catch (_) {}
    }

    if (!crossfadeStarted && remaining <= CROSSFADE_WINDOW_SEC) {
      crossfadeStarted = true;
      crossfadeStartWallMs = wallNow;
      loopStartWallMs = wallNow;
      if (!IS_MOBILE_MEDIA || !loopFrameCache.ready) {
        ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', true);
        loopVideo.playbackRate = 1.0;
      }
      showEnterButton();
    }

    if (crossfadeStarted) {
      const fadeDurationMs = CROSSFADE_WINDOW_SEC * 1100;
      const u = Math.min(1, (wallNow - crossfadeStartWallMs) / fadeDurationMs);
      const blend = u * u * (3 - 2 * u);

      if (u >= 1 || remaining <= 0.05) {
        activateLoopVideo(wallNow);
        return 1;
      }
      return blend;
    }

    return 0;
  }

  function updateEnvelopeFloat(nowMs) {
    if (!gsapApi || !isEnvelopePhase(phase) || dragActive || isAnimatingScrub) return;
    // Onda continua basada en nowMs: nunca salta ni se reinicia al cambiar entre abrir / ver / volver
    const t = nowMs * 0.001;
    const floatY = Math.sin(t * 1.35) * 4.5;
    const floatRotX = Math.cos(t * 0.95) * 1.4;
    const floatRotY = Math.sin(t * 0.8) * 1.8;
    const floatScale = 1 + Math.sin(t * 1.35 + 0.6) * 0.006;

    liftYTo(floatY);
    tiltXTo(floatRotX);
    tiltYTo(floatRotY);
    scaleTo(floatScale);
  }

  function tick(nowMs) {
    rafId = requestAnimationFrame(tick);
    if (document.hidden) return;

    try {
      if (phase === 'bloom_ready') {
        renderMediaAscii(video, null, 0, false);
      } else if (phase === 'bloom') {
        const blendAlpha = updateBloomToLoopTransition(nowMs);
        renderBloomCrossfade(nowMs, blendAlpha);
      } else if (phase === 'loop') {
        renderRosesLoop(nowMs, false);
      } else if (phase === 'morphing') {
        renderSymbolReorderMorph(nowMs);
      } else if (phase === 'heart_puzzle') {
        renderHeartPuzzle(nowMs);
      } else if (phase === 'heart_morphing') {
        renderHeartMorph(nowMs);
      } else if (phase === 'heart_scene') {
        renderHeartLoop(nowMs, false, heartRevealState.light);
      } else if (phase === 'bouquet_morphing') {
        renderBouquetMorph(nowMs);
      } else if (phase === 'bouquet_scene') {
        renderBouquetLoop(nowMs, false, 1);
      } else if (phase === 'panda_morphing') {
        renderPandaMorph(nowMs);
      } else if (phase === 'panda_scene') {
        renderPandaLoop(nowMs, false, 1);
      } else if (phase === 'counter_morphing') {
        renderCounterMorph(nowMs);
      } else if (phase === 'counter_scene') {
        renderCounterScene(nowMs, false);
      } else {
        if (needsStaticRedraw && isEnvelopePhase(phase) && !isAnimatingScrub && !dragActive) {
          needsStaticRedraw = !renderScrubFrame(activeScrubType, scrubState.progress, true);
        }
        if (phase === 'envelope_ready' || phase === 'envelope_opened_ready') {
          updateEnvelopeFloat(nowMs);
        }
      }
    } catch (_) {
      finishMorphToTarget(phase);
    }
  }

  function primeVideoElement(mediaEl, fileKey) {
    try {
      const targetSrc = fileKey ? (blobSrcMap[fileKey] || DIRECT_VIDEO_URL_MAP[fileKey] || fileKey) : null;
      if (targetSrc && !mediaEl.getAttribute('src')) {
        mediaEl.src = targetSrc;
      }
      if (mediaEl.readyState >= 2) {
        mediaEl.pause();
        if (mediaEl.currentTime > 0.04) mediaEl.currentTime = 0;
        return;
      }
      mediaEl.currentTime = 0.001;
      const p = mediaEl.play();
      if (p && typeof p.then === 'function') {
        p.then(() => {
          if (phase === 'bloom' || phase === 'loop' || phase === 'morphing') {
            mediaEl.pause();
            mediaEl.currentTime = 0;
          }
        }).catch(() => {});
      }
    } catch (_) {}
  }

  function startMorphTransition(direction) {
    morphDirection = direction;
    morphPrepared = false;
    morphParticles = [];
    morphWaitStartMs = performance.now();
    reset3DTilt();

    if (direction === 'to_envelope') {
      if (phase === 'bloom') {
        if (IS_MOBILE_MEDIA) {
          releaseVideoElement(video);
          revokeBlobFor('video.mp4');
        } else {
          video.pause();
        }
      }
      if ((!IS_MOBILE_MEDIA || !loopFrameCache.ready) && loopVideo.paused) {
        ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', false);
      }
      if (!frameCaches.open.ready) {
        primeVideoElement(envelopeOpenVideo, 'envelope-open.mp4');
        if (!frameCaches.open.extracting) {
          startFrameExtraction(blobSrcMap['envelope-open.mp4'] || DIRECT_VIDEO_URL_MAP['envelope-open.mp4'], 'open');
        }
      }
      if (!frameCaches.slide.ready) {
        primeVideoElement(envelopeSlideVideo, 'envelope-slide.mp4');
        if (!frameCaches.slide.extracting) {
          startFrameExtraction(blobSrcMap['envelope-slide.mp4'] || DIRECT_VIDEO_URL_MAP['envelope-slide.mp4'], 'slide');
        }
      }
      if (!heartFrameCache.ready && !heartFrameCache.extracting) {
        startHeartFrameExtraction();
      }
      if (!bouquetFrameCache.ready && !bouquetFrameCache.extracting) {
        startBouquetFrameExtraction();
      }
      if (!pandaFrameCache.ready && !pandaFrameCache.extracting) {
        startPandaFrameExtraction();
      }
      hideEnterButton();
      hideActionHint();
      hideBackButton();
    } else {
      if ((!IS_MOBILE_MEDIA || !loopFrameCache.ready) && loopVideo.paused) {
        ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', false);
      }
      hideActionHint();
      hideBackButton();
    }

    morphDurationMs = direction === 'to_envelope' ? MORPH_DURATION_MS : REVERSE_MORPH_MS;
    try {
      prepareSymbolMorph(direction);
      phase = 'morphing';
      morphStartMs = performance.now();
    } catch (_) {
      morphDirection = direction;
      finishMorphToTarget('morphing');
    }
  }

  function handleBackClick() {
    if (isAnimatingScrub || dragActive) return;

    if (phase === 'counter_scene' || phase === 'counter_morphing') {
      morphParticles = [];
      morphPrepared = false;
      window.clearTimeout(counterHintTimer);
      window.clearTimeout(dedicationRevealTimer);
      if (gsapApi) {
        gsapApi.killTweensOf(canvas);
        gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
      }
      hideActionHint();
      hideDedicationText();
      enterPandaScene(true);
      return;
    }

    if (phase === 'panda_scene' || phase === 'panda_morphing') {
      morphParticles = [];
      morphPrepared = false;
      if (gsapApi) {
        gsapApi.killTweensOf(canvas);
        gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
      }
      window.clearTimeout(dedicationRevealTimer);
      pandaVideo.pause();
      hideDedicationText();
      enterBouquetScene(true);
      return;
    }

    if (phase === 'bouquet_scene' || phase === 'bouquet_morphing') {
      morphParticles = [];
      morphPrepared = false;
      if (gsapApi) {
        gsapApi.killTweensOf(canvas);
        gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
      }
      window.clearTimeout(dedicationRevealTimer);
      bouquetVideo.pause();
      hideDedicationText();
      enterHeartScene(true);
      return;
    }

    if (phase === 'heart_scene' || phase === 'heart_morphing') {
      morphParticles = [];
      morphPrepared = false;
      if (gsapApi) {
        gsapApi.killTweensOf(canvas);
        gsapApi.killTweensOf(puzzlePosState);
        gsapApi.killTweensOf(puzzleAnimState);
        gsapApi.killTweensOf(heartRevealState);
        gsapApi.set(canvas, { scale: 1, opacity: 1, rotationX: 0, rotationY: 0, y: 0 });
      }
      window.clearTimeout(dedicationRevealTimer);
      heartVideo.pause();
      hideDedicationText();
      enterEnvelopeOpenedReadyState();
      return;
    }

    if (phase === 'heart_puzzle') {
      if (gsapApi) {
        gsapApi.killTweensOf(puzzlePosState);
        gsapApi.killTweensOf(puzzleAnimState);
      }
      puzzleState.dragging = false;
      puzzleState.locked = false;
      puzzleState.pointerId = null;
      stage.classList.remove('is-dragging', 'is-draggable');
      activeScrubType = 'slide';
      scrubState.progress = 1;
      hideActionHint();
      updateLayout('envelope');
      renderScrubFrame('slide', 1, true);
      finishScrubTo(0, 0.62, 'power2.inOut', () => {
        enterEnvelopeOpenedReadyState();
      });
    } else if (phase === 'envelope_opened_ready') {
      activeScrubType = 'open';
      scrubState.progress = 1;
      hideActionHint();
      finishScrubTo(0, 0.58, 'power2.inOut', () => {
        enterEnvelopeReadyState(0);
      });
    } else if (phase === 'envelope_ready') {
      startMorphTransition('to_roses');
    }
  }

  function beginBloomFromSwipe() {
    if (phase !== 'bloom_ready') return;
    const now = performance.now();
    lastBloomTriggerAtMs = now;
    bloomStartedAtMs = now;
    bloomPausedSinceMs = 0;
    phase = 'bloom';
    bloomSwipe.active = false;
    bloomSwipe.pointerId = null;
    stage.classList.remove('is-dragging');
    hideActionHint();

    // Solo desbloquea loopVideo en el gesto del usuario si no usamos Atlas en RAM (escritorio o fallback)
    if (!IS_MOBILE_MEDIA || !loopFrameCache.ready) {
      const unlockLoop = loopVideo.play();
      if (unlockLoop && typeof unlockLoop.then === 'function') {
        unlockLoop.then(() => {
          if (phase === 'bloom' && !crossfadeStarted) {
            loopVideo.pause();
            loopVideo.currentTime = 0;
          }
        }).catch(() => {});
      }
    }

    if (video.currentTime > 0.08) {
      try {
        video.currentTime = 0;
      } catch (_) {}
    }
    video.playbackRate = 1.0;
    const playPromise = video.play();
    if (playPromise && typeof playPromise.catch === 'function') {
      playPromise.catch(() => {});
    }
  }

  function startAsciiExperience() {
    if (phase !== 'intro') return;
    phase = 'bloom_ready';

    updateLayout('roses');
    introOverlay.classList.add('is-hidden');

    [video, loopVideo, envelopeOpenVideo, envelopeSlideVideo, heartVideo, bouquetVideo, pandaVideo].forEach((v) => {
      if (!v) return;
      v.muted = true;
      v.playsInline = true;
    });

    video.pause();
    video.playbackRate = 1.0;
    try {
      video.currentTime = 0.02;
    } catch (_) {}

    if (!renderMediaAscii(video, null, 0, true)) {
      video.addEventListener('loadeddata', () => {
        if (phase === 'bloom_ready') renderMediaAscii(video, null, 0, true);
      }, { once: true });
    }
    showActionHint('Haz clic para comenzar');

    requestAnimationFrame(() => {
      canvas.classList.add('is-visible');
      rafId = requestAnimationFrame(tick);
    });
  }

  video.addEventListener('canplaythrough', () => {
    if ((!IS_MOBILE_MEDIA || !loopFrameCache.ready) && loopVideo.readyState === 0) {
      loopVideo.load();
    }
  }, { once: true });

  video.addEventListener('ended', () => {
    if (phase === 'bloom') activateLoopVideo();
  });

  video.addEventListener('loadedmetadata', () => {
    if (!isEnvelopePhase(phase)) updateLayout('roses');
  });

  loopVideo.addEventListener('loadedmetadata', () => {
    if (phase === 'loop') updateLayout('roses');
  });

  envelopeOpenVideo.addEventListener('loadeddata', () => {
    if (phase === 'morphing' && !morphPrepared) {
      prepareSymbolMorph(morphDirection);
    } else if (phase === 'envelope_ready') {
      needsStaticRedraw = true;
    }
  });

  envelopeSlideVideo.addEventListener('loadeddata', () => {
    if (phase === 'envelope_opened_ready' || phase === 'heart_puzzle') {
      needsStaticRedraw = true;
    }
  });

  function handleViewportResize(e) {
    const isOrientation = !!(e && e.type === 'orientationchange');
    const isPortraitViewport = isPortraitRotated();
    const curW = stage.clientWidth || (isPortraitViewport ? window.innerHeight : window.innerWidth);
    const curH = stage.clientHeight || (isPortraitViewport ? window.innerWidth : window.innerHeight);
    if (!isOrientation && layout.viewW > 0 && Math.abs(curW - layout.viewW) < 6 && Math.abs(curH - layout.viewH) < 6) {
      return;
    }

    const prevGeom = puzzleGeom;
    updateLayout();
    if (phase === 'heart_puzzle') {
      const nextGeom = computePuzzleGeometry();
      if (puzzleState.locked) {
        puzzlePosState.pieceCx = nextGeom.slotCx;
        puzzlePosState.pieceCy = nextGeom.slotCy;
        puzzlePosState.pieceW = nextGeom.slotInnerW;
        puzzlePosState.pieceH = nextGeom.slotInnerH;
      } else if (prevGeom && prevGeom.viewW > 0 && prevGeom.viewH > 0) {
        const scaleX = nextGeom.viewW / prevGeom.viewW;
        const scaleY = nextGeom.viewH / prevGeom.viewH;
        puzzlePosState.pieceCx *= scaleX;
        puzzlePosState.pieceCy *= scaleY;
        puzzlePosState.pieceW = nextGeom.restW;
        puzzlePosState.pieceH = nextGeom.restH;
      }
      puzzleGeom = nextGeom;
    } else if (isEnvelopePhase(phase) && !isAnimatingScrub && !dragActive) {
      needsStaticRedraw = !renderScrubFrame(activeScrubType, scrubState.progress, true);
    } else if (phase === 'counter_morphing') {
      morphParticles = [];
      morphPrepared = false;
      enterCounterScene();
    } else if (phase === 'panda_morphing') {
      morphParticles = [];
      morphPrepared = false;
      enterPandaScene(true);
    } else if (phase === 'bouquet_morphing') {
      morphParticles = [];
      morphPrepared = false;
      enterBouquetScene(true);
    } else if (phase === 'heart_morphing') {
      morphParticles = [];
      morphPrepared = false;
      enterHeartScene(true);
    } else if (phase === 'bloom_ready') {
      renderMediaAscii(video, null, 0, true);
    } else if (phase === 'heart_scene') {
      renderHeartLoop(performance.now(), true, heartRevealState.light);
    } else if (phase === 'bouquet_scene') {
      renderBouquetLoop(performance.now(), true, 1);
    } else if (phase === 'panda_scene') {
      renderPandaLoop(performance.now(), true, 1);
    } else if (phase === 'counter_scene') {
      renderCounterScene(performance.now(), true);
    } else if (phase === 'morphing') {
      morphPrepared = false;
      prepareSymbolMorph(morphDirection);
    }
  }

  let orientationSettleTimer = null;

  window.addEventListener('resize', handleViewportResize);
  window.addEventListener('orientationchange', () => {
    window.requestAnimationFrame(() => handleViewportResize({ type: 'orientationchange' }));
    window.clearTimeout(orientationSettleTimer);
    orientationSettleTimer = window.setTimeout(() => {
      handleViewportResize({ type: 'orientationchange' });
    }, 180);
  });
  if (window.visualViewport) {
    window.visualViewport.addEventListener('resize', handleViewportResize);
  }
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      if (phase === 'bloom' && !video.paused) {
        try { video.pause(); } catch (_) {}
      }
      bloomPausedSinceMs = 0;
      return;
    }
    lastRenderKey = '';
    lastScrubDrawKey = '';
    needsStaticRedraw = true;
    bloomPausedSinceMs = 0;
    if (phase === 'bloom' && video.paused) {
      const vp = video.play();
      if (vp && typeof vp.catch === 'function') vp.catch(() => {});
    } else if (phase === 'loop' && (!IS_MOBILE_MEDIA || !loopFrameCache.ready) && loopVideo.paused) {
      ensureFallbackVideoPlaying(loopVideo, 'roses-loop.mp4', false);
    } else if (phase === 'heart_scene' && !heartFrameCache.ready && heartVideo.paused) {
      ensureFallbackVideoPlaying(heartVideo, 'heart-loop.mp4', false);
    } else if (phase === 'bouquet_scene' && !bouquetFrameCache.ready && bouquetVideo.paused) {
      ensureFallbackVideoPlaying(bouquetVideo, 'bouquet-loop.mp4', false);
    } else if (phase === 'panda_scene' && !pandaFrameCache.ready && pandaVideo.paused) {
      ensureFallbackVideoPlaying(pandaVideo, 'panda-loop.mp4', false);
    }
  });

  /* =========================================================
     Interactividad Liquid Glass del botón "Entrar" y "Volver"
     ========================================================= */
  enterBtn.addEventListener('pointermove', (e) => {
    const rect = enterBtn.getBoundingClientRect();
    if (!rect.width || !rect.height) return;

    const xPct = ((e.clientX - rect.left) / rect.width) * 100;
    const yPct = ((e.clientY - rect.top) / rect.height) * 100;
    const tiltY = ((e.clientX - rect.left) / rect.width - 0.5) * 9;
    const tiltX = (0.5 - (e.clientY - rect.top) / rect.height) * 9;

    enterBtn.style.setProperty('--mx', `${xPct.toFixed(1)}%`);
    enterBtn.style.setProperty('--my', `${yPct.toFixed(1)}%`);
    enterBtn.style.setProperty('--tilt-x', `${tiltX.toFixed(2)}deg`);
    enterBtn.style.setProperty('--tilt-y', `${tiltY.toFixed(2)}deg`);
    enterBtn.style.setProperty('--glint-opacity', '1');
  });

  enterBtn.addEventListener('pointerleave', () => {
    enterBtn.style.setProperty('--tilt-x', '0deg');
    enterBtn.style.setProperty('--tilt-y', '0deg');
    enterBtn.style.setProperty('--glint-opacity', '0');
  });

  enterBtn.addEventListener('click', (e) => {
    e.stopPropagation();
    const rect = enterBtn.getBoundingClientRect();
    const rx = rect.width ? ((e.clientX ? e.clientX - rect.left : rect.width * 0.5) / rect.width) * 100 : 50;
    const ry = rect.height ? ((e.clientY ? e.clientY - rect.top : rect.height * 0.5) / rect.height) * 100 : 50;

    enterBtn.style.setProperty('--rx', `${rx.toFixed(1)}%`);
    enterBtn.style.setProperty('--ry', `${ry.toFixed(1)}%`);

    enterBtn.classList.remove('is-pressed', 'is-rippling');
    void enterBtn.offsetWidth;
    enterBtn.classList.add('is-pressed', 'is-rippling');

    window.setTimeout(() => {
      enterBtn.classList.remove('is-pressed');
    }, 220);

    if (phase === 'bloom' || phase === 'loop') {
      startMorphTransition('to_envelope');
    }
  });

  backBtn.addEventListener('pointerdown', (e) => {
    e.stopPropagation();
  });

  backBtn.addEventListener('click', (e) => {
    e.stopPropagation();
    handleBackClick();
  });

  function advanceSceneFromStageInput() {
    const now = performance.now();
    if (now - lastSceneAdvanceAtMs < 320) return true;

    if (phase === 'heart_scene') {
      lastSceneAdvanceAtMs = now;
      bouquetStartWallMs = now;
      if (!bouquetFrameCache.ready) {
        if (IS_MOBILE_MEDIA) releaseVideoElement(heartVideo);
        ensureFallbackVideoPlaying(bouquetVideo, 'bouquet-loop.mp4', true);
      }
      startBouquetMorphTransition();
      return true;
    }

    if (phase === 'bouquet_scene') {
      lastSceneAdvanceAtMs = now;
      pandaStartWallMs = now;
      if (!pandaFrameCache.ready) {
        if (IS_MOBILE_MEDIA) releaseVideoElement(bouquetVideo);
        ensureFallbackVideoPlaying(pandaVideo, 'panda-loop.mp4', true);
      }
      startPandaMorphTransition();
      return true;
    }

    if (phase === 'panda_scene') {
      lastSceneAdvanceAtMs = now;
      startCounterMorphTransition();
      return true;
    }

    if (phase === 'counter_scene') {
      lastSceneAdvanceAtMs = now;
      handleCounterLeftClick();
      return true;
    }

    return false;
  }

  let lastPointerActivityAtMs = 0;

  function resetOrphanedPointerState() {
    bloomSwipe.active = false;
    bloomSwipe.pointerId = null;
    if (puzzleState.dragging) {
      puzzleState.dragging = false;
      puzzleState.pointerId = null;
    }
    if (dragActive) {
      dragActive = false;
      dragPointerId = null;
      if (isScrubbablePhase(phase)) {
        settleScrubAfterInput(dragTargetProgress, 0);
      }
    }
    stage.classList.remove('is-dragging');
  }

  /* =========================================================
     Gestos Táctiles / Ratón / Rueda para abrir y deslizar en 3D con GSAP
     ========================================================= */
  stage.addEventListener('pointerdown', (e) => {
    if (e.target === backBtn || backBtn.contains(e.target)) return;
    if (e.target === enterBtn || enterBtn.contains(e.target)) return;

    const now = performance.now();
    // Auto-libera gestos huérfanos si el SO móvil interceptó un pointerup/pointercancel
    if (
      (bloomSwipe.active || dragActive || puzzleState.dragging) &&
      lastPointerActivityAtMs > 0 &&
      now - lastPointerActivityAtMs > 2500
    ) {
      resetOrphanedPointerState();
    }
    lastPointerActivityAtMs = now;

    if (phase === 'bloom_ready') {
      if (bloomSwipe.active) return;
      const pt = getStageCoords(e);
      bloomSwipe.active = true;
      bloomSwipe.pointerId = e.pointerId;
      bloomSwipe.startX = pt.x;
      bloomSwipe.startY = pt.y;
      stage.classList.add('is-dragging');
      try {
        stage.setPointerCapture(e.pointerId);
      } catch (_) {}
      return;
    }

    if (advanceSceneFromStageInput()) {
      return;
    }

    if (phase === 'heart_puzzle') {
      if (puzzleState.locked || puzzleState.dragging || !puzzleGeom) return;
      const pt = getStageCoords(e);
      const hitHalfW = Math.max(48, puzzlePosState.pieceW * 0.56);
      const hitHalfH = Math.max(48, puzzlePosState.pieceH * 0.56);
      if (
        Math.abs(pt.x - puzzlePosState.pieceCx) <= hitHalfW &&
        Math.abs(pt.y - puzzlePosState.pieceCy) <= hitHalfH
      ) {
        puzzleState.dragging = true;
        puzzleState.hasGrabbed = true;
        puzzleState.pointerId = e.pointerId;
        puzzleState.grabOffsetX = puzzlePosState.pieceCx - pt.x;
        puzzleState.grabOffsetY = puzzlePosState.pieceCy - pt.y;
        if (gsapApi) {
          gsapApi.killTweensOf(puzzlePosState);
          gsapApi.to(puzzleAnimState, {
            swapProgress: 1,
            outlineReveal: 1,
            duration: 0.22,
            ease: 'power2.out',
          });
        } else {
          puzzleAnimState.swapProgress = 1;
          puzzleAnimState.outlineReveal = 1;
        }
        showActionHint('Ponlo en el lugar correcto');
        stage.classList.add('is-dragging');
        try {
          stage.setPointerCapture(e.pointerId);
        } catch (_) {}
      }
      return;
    }

    if (!isScrubbablePhase(phase) || isAnimatingScrub || dragActive) return;

    const pt = getStageCoords(e);
    dragActive = true;
    dragPointerId = e.pointerId;
    dragStartX = pt.x;
    dragStartY = pt.y;
    dragStartProgress = scrubState.progress;
    dragTargetProgress = scrubState.progress;
    // Siempre en la misma dirección hacia arriba (o hacia la derecha si el teléfono está en vertical)
    dragDirectionSign = -1;
    dragSamples = [{ p: scrubState.progress, t: performance.now() }];

    stage.classList.add('is-dragging');
    try {
      stage.setPointerCapture(e.pointerId);
    } catch (_) {}
  });

  stage.addEventListener('pointermove', (e) => {
    if (bloomSwipe.active || dragActive || puzzleState.dragging) {
      lastPointerActivityAtMs = performance.now();
    }
    const pt = getStageCoords(e);
    if (phase === 'bloom_ready') {
      if (!bloomSwipe.active || e.pointerId !== bloomSwipe.pointerId) return;
      return;
    }

    if (phase === 'heart_puzzle') {
      if (!puzzleState.dragging || e.pointerId !== puzzleState.pointerId || !puzzleGeom || puzzleState.locked) {
        return;
      }
      const padX = puzzlePosState.pieceW * 0.35;
      const padY = puzzlePosState.pieceH * 0.35;
      puzzlePosState.pieceCx = Math.max(padX, Math.min(puzzleGeom.viewW - padX, pt.x + puzzleState.grabOffsetX));
      puzzlePosState.pieceCy = Math.max(padY, Math.min(puzzleGeom.viewH - padY, pt.y + puzzleState.grabOffsetY));
      const dist = Math.hypot(puzzlePosState.pieceCx - puzzleGeom.slotCx, puzzlePosState.pieceCy - puzzleGeom.slotCy);
      puzzleAnimState.proximity = 1 - clamp01(dist / (puzzleGeom.snapRadius * 2.1));
      return;
    }

    if (isScrubbablePhase(phase) && !dragActive && !isAnimatingScrub && gsapApi) {
      const vw = layout.viewW || window.innerWidth || 1;
      const vh = layout.viewH || window.innerHeight || 1;
      tiltYTo(((pt.x / vw) - 0.5) * 4);
      tiltXTo(-((pt.y / vh) - 0.5) * 4);
      return;
    }

    if (!dragActive || e.pointerId !== dragPointerId) return;

    const dy = pt.y - dragStartY;
    const dragSpanPx = Math.max(210, Math.min(340, (layout.viewH || stage.clientHeight || window.innerHeight) * 0.62));

    // Solo avanza deslizando hacia arriba en horizontal (o hacia la derecha en vertical), nunca invertido
    const signedMove = -dy;
    dragTargetProgress = clamp01(dragStartProgress + signedMove / dragSpanPx);

    const now = performance.now();
    dragSamples.push({ p: dragTargetProgress, t: now });
    while (dragSamples.length > 6 || (dragSamples.length > 2 && now - dragSamples[0].t > 100)) {
      dragSamples.shift();
    }

    apply3DTiltFromInteraction(pt.x, pt.y, dragTargetProgress, -1);
    scrubToTarget(dragTargetProgress);
  });

  function finishPointerDrag(e) {
    if (phase === 'bloom_ready' && bloomSwipe.active) {
      if (e && e.pointerId !== undefined && e.pointerId !== bloomSwipe.pointerId) return;
      bloomSwipe.active = false;
      bloomSwipe.pointerId = null;
      stage.classList.remove('is-dragging');
      try {
        if (e && e.pointerId !== undefined) stage.releasePointerCapture(e.pointerId);
      } catch (_) {}
      beginBloomFromSwipe();
      return;
    }

    if (phase === 'bloom' && video.paused) {
      const rp = video.play();
      if (rp && typeof rp.catch === 'function') rp.catch(() => {});
    }

    if (phase === 'heart_puzzle' && puzzleState.dragging) {
      if (e && e.pointerId !== undefined && e.pointerId !== puzzleState.pointerId) return;
      puzzleState.dragging = false;
      puzzleState.pointerId = null;
      stage.classList.remove('is-dragging');
      try {
        if (e && e.pointerId !== undefined) stage.releasePointerCapture(e.pointerId);
      } catch (_) {}

      if (puzzleGeom && !puzzleState.locked) {
        const dist = Math.hypot(puzzlePosState.pieceCx - puzzleGeom.slotCx, puzzlePosState.pieceCy - puzzleGeom.slotCy);
        if (dist <= puzzleGeom.snapRadius) {
          completeHeartPuzzle();
        } else {
          puzzleAnimState.proximity = 1 - clamp01(dist / (puzzleGeom.snapRadius * 2.1));
        }
      }
      return;
    }

    if (!dragActive || (e && e.pointerId !== undefined && e.pointerId !== dragPointerId)) return;
    dragActive = false;
    dragPointerId = null;
    stage.classList.remove('is-dragging');
    try {
      if (e && e.pointerId !== undefined) stage.releasePointerCapture(e.pointerId);
    } catch (_) {}

    let velPerSec = 0;
    if (dragSamples.length >= 2) {
      const first = dragSamples[0];
      const last = dragSamples[dragSamples.length - 1];
      const dt = (last.t - first.t) / 1000;
      if (dt > 0.005) {
        velPerSec = (last.p - first.p) / dt;
      }
    }

    settleScrubAfterInput(dragTargetProgress, velPerSec);
  }

  stage.addEventListener('pointerup', finishPointerDrag);
  stage.addEventListener('pointercancel', finishPointerDrag);
  stage.addEventListener('lostpointercapture', finishPointerDrag);
  window.addEventListener('pointerup', finishPointerDrag);
  window.addEventListener('pointercancel', finishPointerDrag);
  window.addEventListener('blur', resetOrphanedPointerState);
  stage.addEventListener('touchend', (e) => {
    if (e.target === backBtn || backBtn.contains(e.target)) return;
    if (e.target === enterBtn || enterBtn.contains(e.target)) return;
    if (phase === 'bloom_ready' && performance.now() - lastBloomTriggerAtMs > 400) {
      beginBloomFromSwipe();
    }
  }, { passive: true });
  stage.addEventListener('click', (e) => {
    if (e.target === backBtn || backBtn.contains(e.target)) return;
    if (e.target === enterBtn || enterBtn.contains(e.target)) return;
    if (phase === 'bloom_ready' && performance.now() - lastBloomTriggerAtMs > 400) {
      beginBloomFromSwipe();
      return;
    }
    advanceSceneFromStageInput();
  });
  stage.addEventListener('pointerleave', () => {
    if (!dragActive && isScrubbablePhase(phase)) reset3DTilt();
  });

  // Recuperación automática si el SO móvil purga la superficie del canvas (contextlost)
  canvas.addEventListener('contextlost', (e) => {
    if (e && typeof e.preventDefault === 'function') e.preventDefault();
    clearActiveRunsCache();
    lastRenderKey = '';
    lastScrubDrawKey = '';
  });
  canvas.addEventListener('contextrestored', () => {
    clearActiveRunsCache();
    updateLayout();
    needsStaticRedraw = true;
    if (phase === 'bloom_ready') {
      renderMediaAscii(video, null, 0, true);
    } else if (phase === 'heart_scene') {
      renderHeartLoop(performance.now(), true, heartRevealState.light);
    } else if (phase === 'bouquet_scene') {
      renderBouquetLoop(performance.now(), true, 1);
    } else if (phase === 'panda_scene') {
      renderPandaLoop(performance.now(), true, 1);
    } else if (phase === 'counter_scene') {
      renderCounterScene(performance.now(), true);
    }
  });

  // Soporte fluido con rueda/trackpad también sincronizado con GSAP
  stage.addEventListener(
    'wheel',
    (e) => {
      if (phase === 'bloom_ready') {
        if (Math.abs(e.deltaY) + Math.abs(e.deltaX) >= 18) {
          e.preventDefault();
          beginBloomFromSwipe();
        }
        return;
      }
      if (!isScrubbablePhase(phase) || isAnimatingScrub || dragActive) return;
      if (performance.now() < scrubUnlockAtMs) return;
      e.preventDefault();

      const delta = Math.abs(e.deltaY) >= Math.abs(e.deltaX) ? e.deltaY : e.deltaX;
      // Scroll unidireccional hacia arriba/adelante (no permite avance invertido accidental)
      const step = -delta / 360;

      dragTargetProgress = clamp01(scrubState.progress + step);
      scrubToTarget(dragTargetProgress);
      apply3DTiltFromInteraction(e.clientX || layout.viewW * 0.5, e.clientY || layout.viewH * 0.5, dragTargetProgress, -1);

      window.clearTimeout(wheelIdleTimer);
      wheelIdleTimer = window.setTimeout(() => {
        if (!dragActive && isScrubbablePhase(phase)) {
          settleScrubAfterInput(dragTargetProgress, 0);
        }
      }, 170);
    },
    { passive: false }
  );

  /* =========================================================
     Sistema de Precarga en RAM (Blob URLs) durante la pantalla de carga inicial
     ========================================================= */
  async function fetchAsBlobUrl(url, onProgress) {
    const controller = typeof AbortController === 'function' ? new AbortController() : null;
    let inactivityTimer = null;
    let hardTimer = null;
    const armInactivity = () => {
      if (!controller) return;
      window.clearTimeout(inactivityTimer);
      inactivityTimer = window.setTimeout(() => {
        try { controller.abort(); } catch (_) {}
      }, 12000);
    };
    if (controller) {
      armInactivity();
      hardTimer = window.setTimeout(() => {
        try { controller.abort(); } catch (_) {}
      }, 28000);
    }

    try {
      const res = await fetch(url, controller ? { signal: controller.signal } : undefined);
      if (!res.ok) {
        onProgress(1);
        return url;
      }
      const total = Number(res.headers.get('content-length')) || 0;
      if (!res.body || !total) {
        const blob = await res.blob();
        onProgress(1);
        return URL.createObjectURL(blob);
      }

      const reader = res.body.getReader();
      const chunks = [];
      let received = 0;
      while (true) {
        armInactivity();
        const { done, value } = await reader.read();
        if (done) break;
        chunks.push(value);
        received += value.length;
        onProgress(Math.min(1, received / total));
      }
      const blob = new Blob(chunks, { type: 'video/mp4' });
      onProgress(1);
      return URL.createObjectURL(blob);
    } catch (_) {
      onProgress(1);
      return url;
    } finally {
      window.clearTimeout(inactivityTimer);
      window.clearTimeout(hardTimer);
    }
  }

  async function preloadAllAndStart() {
    const assets = ['video.mp4', 'roses-loop.mp4', 'envelope-open.mp4', 'envelope-slide.mp4', 'heart-loop.mp4', 'bouquet-loop.mp4', 'panda-loop.mp4'];
    const fetchUrlMap = DIRECT_VIDEO_URL_MAP;
    const progressByFile = {
      'video.mp4': 0,
      'roses-loop.mp4': 0,
      'envelope-open.mp4': 0,
      'envelope-slide.mp4': 0,
      'heart-loop.mp4': 0,
      'bouquet-loop.mp4': 0,
      'panda-loop.mp4': 0,
    };
    const decodeByKey = {
      loop: IS_MOBILE_MEDIA ? 0 : 1,
      open: 0,
      slide: 0,
      heart: 0,
      bouquet: 0,
      panda: 0,
    };

    function updateProgressBar() {
      if (!loadFill) return;
      const downloadRatio =
        progressByFile['video.mp4'] * 0.26 +
        progressByFile['roses-loop.mp4'] * 0.15 +
        progressByFile['envelope-open.mp4'] * 0.09 +
        progressByFile['envelope-slide.mp4'] * 0.11 +
        progressByFile['heart-loop.mp4'] * 0.13 +
        progressByFile['bouquet-loop.mp4'] * 0.13 +
        progressByFile['panda-loop.mp4'] * 0.13;
      const decodeRatio = IS_MOBILE_MEDIA
        ? (decodeByKey.loop + decodeByKey.open + decodeByKey.slide + decodeByKey.heart + decodeByKey.bouquet + decodeByKey.panda) / 6
        : (decodeByKey.open + decodeByKey.slide + decodeByKey.heart + decodeByKey.bouquet + decodeByKey.panda) * 0.2;
      const totalProgress = downloadRatio * 0.42 + decodeRatio * 0.58;
      loadFill.style.transform = `scaleX(${Math.max(0.05, Math.min(1, totalProgress)).toFixed(3)})`;
    }

    function extractCachePromise(startFn, key) {
      return new Promise((resolve) => {
        startFn(resolve, (p) => {
          decodeByKey[key] = Math.max(decodeByKey[key], clamp01(p));
          updateProgressBar();
        });
      });
    }

    const minIntroPromise = new Promise((resolve) => {
      window.setTimeout(resolve, INTRO_DURATION_MS);
    });

    const puzzleImagesPromise = Promise.all([
      loadImageAsset(heartPieceImg, 'heart-piece.png').then((ok) => {
        heartPieceReady = ok && heartPieceImg.naturalWidth > 0;
      }),
      loadImageAsset(heartOutlineImg, 'heart-outline.png').then((ok) => {
        heartOutlineReady = ok && heartOutlineImg.naturalWidth > 0;
        if (heartOutlineReady) {
          outlineBoostCanvas = buildOutlineBoostCanvas();
        }
      }),
    ]);

    const downloadAndDecodePromise = Promise.all(
      assets.map(async (name) => {
        const blobUrl = await fetchAsBlobUrl(fetchUrlMap[name] || name, (p) => {
          progressByFile[name] = p;
          updateProgressBar();
        });
        blobSrcMap[name] = blobUrl;
      })
    ).then(async () => {
      video.src = blobSrcMap['video.mp4'];
      video.load();
      if (!IS_MOBILE_MEDIA) {
        loopVideo.src = blobSrcMap['roses-loop.mp4'];
        loopVideo.load();
      }

      const videoReady = new Promise((resolve) => {
        if (video.readyState >= 2) {
          resolve();
          return;
        }
        const done = () => resolve();
        video.addEventListener('loadeddata', done, { once: true });
        window.setTimeout(done, 1500);
      });

      if (IS_MOBILE_MEDIA) {
        await videoReady;
        await extractCachePromise(startLoopFrameExtraction, 'loop');
        if (loopFrameCache.ready) {
          releaseVideoElement(loopVideo);
          revokeBlobFor('roses-loop.mp4');
        } else {
          loopVideo.src = blobSrcMap['roses-loop.mp4'];
          loopVideo.load();
        }
        await sleepMs(30);

        await extractCachePromise((done, prog) => startFrameExtraction(blobSrcMap['envelope-open.mp4'], 'open', done, prog), 'open');
        if (frameCaches.open.ready) revokeBlobFor('envelope-open.mp4');
        await sleepMs(30);

        await extractCachePromise((done, prog) => startFrameExtraction(blobSrcMap['envelope-slide.mp4'], 'slide', done, prog), 'slide');
        if (frameCaches.slide.ready) revokeBlobFor('envelope-slide.mp4');
        await sleepMs(30);

        await extractCachePromise(startHeartFrameExtraction, 'heart');
        if (heartFrameCache.ready) revokeBlobFor('heart-loop.mp4');
        await sleepMs(30);

        await extractCachePromise(startBouquetFrameExtraction, 'bouquet');
        if (bouquetFrameCache.ready) revokeBlobFor('bouquet-loop.mp4');
        await sleepMs(30);

        await extractCachePromise(startPandaFrameExtraction, 'panda');
        if (pandaFrameCache.ready) revokeBlobFor('panda-loop.mp4');
      } else {
        await Promise.all([
          videoReady,
          Promise.all([
            extractCachePromise((done, prog) => startFrameExtraction(blobSrcMap['envelope-open.mp4'], 'open', done, prog), 'open'),
            extractCachePromise((done, prog) => startFrameExtraction(blobSrcMap['envelope-slide.mp4'], 'slide', done, prog), 'slide'),
          ]).then(() => {
            if (frameCaches.open.ready) revokeBlobFor('envelope-open.mp4');
            if (frameCaches.slide.ready) revokeBlobFor('envelope-slide.mp4');
            return Promise.all([
              extractCachePromise(startHeartFrameExtraction, 'heart'),
              extractCachePromise(startBouquetFrameExtraction, 'bouquet'),
            ]);
          }).then(() => {
            if (heartFrameCache.ready) revokeBlobFor('heart-loop.mp4');
            if (bouquetFrameCache.ready) revokeBlobFor('bouquet-loop.mp4');
            return extractCachePromise(startPandaFrameExtraction, 'panda');
          }).then(() => {
            if (pandaFrameCache.ready) revokeBlobFor('panda-loop.mp4');
          }),
        ]);
      }

      if (frameCaches.open.ready) {
        buildEnvelopeTargetCache();
      }
      prewarmAllLayoutFonts();
    });

    const preloadDeadlineMs = IS_MOBILE_MEDIA ? 26000 : 35000;
    const boundedPreloadPromise = Promise.race([
      Promise.all([downloadAndDecodePromise, puzzleImagesPromise]),
      sleepMs(preloadDeadlineMs),
    ]);

    await Promise.all([minIntroPromise, boundedPreloadPromise]);
    if (!video.getAttribute('src')) {
      video.src = blobSrcMap['video.mp4'] || DIRECT_VIDEO_URL_MAP['video.mp4'];
      video.load();
    }
    if (loadFill) loadFill.style.transform = 'scaleX(1)';
    startAsciiExperience();
  }

  preloadAllAndStart();
})();
