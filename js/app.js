/* =========================================================================
   Derivades — interfície, XP i rànquing
   ========================================================================= */
(function () {
'use strict';
const C = window.Core;
C.setMath(window.math);
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const K = (tex, display) => { try { return katex.renderToString(tex, { throwOnError: false, displayMode: !!display }); } catch (e) { return esc(tex); } };
const md = s => esc(s).replace(/&lt;(\/?)b&gt;/g, '<$1b>').replace(/\$([^$]+)\$/g, (m, t) => K(t.replace(/&#39;/g, "'").replace(/&amp;/g, '&')));
const rnd = () => Math.floor(Math.random() * 2147483647);

/* ---------- Matemàtiques amb Bogdan ---------- */
const BOG = {
  web: 'https://matematiquesambogdan.wordpress.com/',
  webT: 'matematiquesambogdan.wordpress.com',
  yt: 'https://www.youtube.com/channel/UCtQ7xlqy0AAmy7JGgekpPoA',
  ig: 'https://www.instagram.com/matesambogdan/',
};
const A = (href, txt, cls) => `<a href="${href}" target="_blank" rel="noopener"${cls ? ` class="${cls}"` : ''}>${txt}</a>`;
function bogdanBox() {
  return `<div class="box lgray bog"><div class="hd">Més recursos de Matemàtiques amb Bogdan</div><div class="bd">
    <p>Aquesta web està <b>basada en el recull «Derivades de 100 funcions»</b> de <b>Bogdan Crintea · Matemàtiques amb Bogdan</b>: les 100 funcions i els vídeos de solució són seus, i el format segueix el dels seus reculls. Si vols practicar més exercicis de matemàtiques, hi trobaràs materials organitzats per <b>nivells</b> i <b>temes</b>:</p>
    <p class="bigl">${A(BOG.web, BOG.webT)}</p>
    <div class="soc">
      ${A(BOG.yt, '<span class="ico yt">▶</span><span><b>Canal de YouTube</b><small>Exercicis resolts pas a pas en vídeo</small></span>', 'socb')}
      ${A(BOG.ig, '<span class="ico ig">◎</span><span><b>@matesambogdan</b><small>Nous vídeos i recursos per preparar exàmens</small></span>', 'socb')}
      ${A(BOG.web, '<span class="ico wb">✦</span><span><b>Web</b><small>Més documents i exercicis per nivells</small></span>', 'socb')}
    </div>
  </div></div>`;
}
function continuaBox() {
  return `<div class="continua"><div class="ct">Continua practicant</div><div class="cs">Més exercicis, vídeos i recursos de matemàtiques</div>
    <p><b>Matemàtiques amb Bogdan</b> — a la web trobaràs més documents, exercicis resolts i vídeos organitzats per nivell i per tema:</p>
    <p class="bigl">${A(BOG.web, BOG.webT)}</p>
    <p>Segueix el projecte a ${A(BOG.yt, '<b>YouTube</b>')} i a ${A(BOG.ig, '<b>Instagram @matesambogdan</b>')}.</p>
    <p class="muted"><i>Practica, comprova i aprèn pas a pas.</i></p></div>`;
}

/* ---------- Dades ---------- */
const LS = 'derivades.v1';
let DB = (() => {
  try { const d = JSON.parse(localStorage.getItem(LS)); if (d && d.profiles) return d; } catch (e) { /* buit */ }
  return { current: null, profiles: {}, settings: { unlockAll: false, mode: 'write' } };
})();
const save = () => { try { localStorage.setItem(LS, JSON.stringify(DB)); } catch (e) { /* ple */ } };
const me = () => DB.profiles[DB.current];
function newProfile(name) {
  const id = 'p' + Date.now().toString(36) + Math.floor(Math.random() * 1e4);
  DB.profiles[id] = { id, name: name.slice(0, 24), xp: 0, rating: 1000, streak: 0, best: 0, correct: 0, total: 0, blocs: {}, pdf: {}, errors: [], ach: {}, timeBest: 0, hist: [1000], d3: 0, created: Date.now() };
  DB.current = id; save();
}
const bs = b => { const p = me(); return (p.blocs[b] = p.blocs[b] || { c: [0, 0, 0, 0], t: [0, 0, 0, 0] }); };
const blocCorrect = b => bs(b).c.reduce((a, x) => a + x, 0);
const blocUnlocked = b => b === 1 || DB.settings.unlockAll || blocCorrect(b - 1) >= 5;
const diffUnlocked = (b, d) => d === 1 || DB.settings.unlockAll || bs(b).c[d - 1] >= 5;
const starsOf = b => [1, 2, 3].filter(d => bs(b).c[d] >= 10).length;
const maxDiff = b => (diffUnlocked(b, 3) ? 3 : diffUnlocked(b, 2) ? 2 : 1);
const starsHTML = n => `<span class="stars">${'★'.repeat(n)}<span class="off">${'★'.repeat(3 - n)}</span></span>`;

/* ---------- Nivells i lligues ---------- */
const xpFor = L => 50 * L * (L - 1); // XP acumulada per arribar al nivell L
const levelOf = xp => { let L = 1; while (xpFor(L + 1) <= xp) L++; return L; };
const TIERS = [
  { n: 'Ferro', min: 0, c: '#6f7378' }, { n: 'Bronze', min: 900, c: '#a8622f' }, { n: 'Plata', min: 1100, c: '#8794a3' },
  { n: 'Or', min: 1300, c: '#c99a0e' }, { n: 'Platí', min: 1500, c: '#2a9d8f' }, { n: 'Diamant', min: 1700, c: '#3f74d8' },
  { n: 'Mestre', min: 1900, c: '#8b3fc4' }, { n: 'Gran Mestre', min: 2100, c: '#c8323f' },
];
function tierOf(r) {
  let i = 0; TIERS.forEach((t, k) => { if (r >= t.min) i = k; });
  const t = TIERS[i]; let div = '';
  if (i < 6) {
    const lo = i === 0 ? 750 : t.min, hi = TIERS[i + 1].min, step = (hi - lo) / 3;
    div = r < lo + step ? 'III' : r < lo + 2 * step ? 'II' : 'I';
  }
  return { ...t, i, div, label: t.n + (div ? ' ' + div : '') };
}
const BOTS = [
  { name: 'Gauss', rating: 2180 }, { name: 'Euler', rating: 1960 }, { name: 'Riemann', rating: 1780 }, { name: 'Leibniz', rating: 1610 },
  { name: 'Cauchy', rating: 1450 }, { name: 'Fermat', rating: 1290 }, { name: 'Agnesi', rating: 1160 }, { name: 'Novell', rating: 940 },
];

/* ---------- Assoliments ---------- */
const ACH = [
  { id: 'first', ic: '🎯', t: 'Primer encert', d: 'Calcula la teva primera derivada', ok: p => p.correct >= 1 },
  { id: 's5', ic: '🔥', t: 'Ratxa de 5', d: '5 encerts seguits', ok: p => p.best >= 5 },
  { id: 's10', ic: '🔥', t: 'Ratxa de 10', d: '10 encerts seguits', ok: p => p.best >= 10 },
  { id: 's25', ic: '☄️', t: 'Imparable', d: '25 encerts seguits', ok: p => p.best >= 25 },
  { id: 'c50', ic: '📘', t: 'Mig centenar', d: '50 encerts', ok: p => p.correct >= 50 },
  { id: 'c200', ic: '📚', t: 'Màquina de derivar', d: '200 encerts', ok: p => p.correct >= 200 },
  { id: 'c1000', ic: '🏛️', t: 'Llegenda', d: '1000 encerts', ok: p => p.correct >= 1000 },
  { id: 'pdf10', ic: '📄', t: 'Lector del PDF', d: '10 funcions del PDF derivades', ok: p => Object.keys(p.pdf).length >= 10 },
  { id: 'pdf100', ic: '🏆', t: 'PDF complet', d: 'Les 100 funcions del PDF', ok: p => Object.keys(p.pdf).length >= 100 },
  { id: 'd3', ic: '🧗', t: 'Nivell avançat', d: 'Encerta un exercici de nivell 3', ok: p => p.d3 >= 1 },
  { id: 'star', ic: '⭐', t: 'Bloc dominat', d: 'Les 3 estrelles d\'un bloc', ok: p => C.BLOCS.some(B => [1, 2, 3].every(d => (p.blocs[B.id] || { c: [] }).c[d] >= 10)) },
  { id: 'all', ic: '🗝️', t: 'Tots els blocs', d: 'Desbloqueja el bloc 10 jugant', ok: p => ((p.blocs[9] || { c: [0, 0, 0, 0] }).c.reduce((a, x) => a + x, 0) >= 5) },
  { id: 'gold', ic: '🥇', t: 'Lliga d\'Or', d: 'Arriba a 1300 punts', ok: p => p.rating >= 1300 },
  { id: 'diam', ic: '💎', t: 'Diamant', d: 'Arriba a 1700 punts', ok: p => p.rating >= 1700 },
  { id: 'mest', ic: '👑', t: 'Mestre', d: 'Arriba a 1900 punts', ok: p => p.rating >= 1900 },
  { id: 'time15', ic: '⏱️', t: 'Contrarellotge', d: '15 encerts en una partida de 3 min', ok: p => p.timeBest >= 15 },
];
function checkAch() {
  const p = me();
  ACH.forEach(a => { if (!p.ach[a.id] && a.ok(p)) { p.ach[a.id] = Date.now(); toast(`${a.ic} Assoliment: <b>${esc(a.t)}</b>`, true); } });
}

/* ---------- Toasts ---------- */
function toast(html, gold) {
  const el = document.createElement('div'); el.className = 'toast' + (gold ? ' gold' : ''); el.innerHTML = html;
  $('#toasts').appendChild(el); setTimeout(() => el.remove(), 3800);
}

/* ---------- Vistes ---------- */
let V = { name: 'home' };
let S = null; // sessió de joc
let timerId = null;
const go = v => { V = v; if (v.name !== 'play' && timerId) { clearInterval(timerId); timerId = null; } render(); window.scrollTo(0, 0); };

function shell(right, inner) {
  return `<div class="page"><div class="runhead"><span>${A(BOG.web, 'Matemàtiques amb Bogdan')} · <a href="#" data-go="home">Derivades infinites</a></span><span>${right || 'Càlcul diferencial'}</span></div><main>${inner}</main>
  <div class="pagefoot"><div>Basat en <b>${A(BOG.web, 'Matemàtiques amb Bogdan')}</b> — «Derivades de 100 funcions» (Bogdan Crintea)</div><div>${A(BOG.web, 'Web')} · ${A(BOG.yt, 'YouTube')} · ${A(BOG.ig, 'Instagram @matesambogdan')}</div><div class="small">El progrés es desa en aquest navegador.</div></div></div>`;
}

function render() {
  const app = $('#app');
  if (!DB.current || !me()) { app.innerHTML = viewWelcome(); bind(); return; }
  const fnv = { home: viewHome, bloc: viewBloc, play: viewPlay, pdf: viewPdfList, ach: viewAch, players: viewPlayers, help: viewHelp, summary: viewSummary }[V.name] || viewHome;
  app.innerHTML = fnv();
  bind();
  if (V.name === 'play') afterPlayRender();
}

function coverHTML(sub) {
  return `<div class="cover"><p class="t1">Derivades infinites</p><p class="t2">basat en el material de <b>${A(BOG.web, 'Matemàtiques amb Bogdan', 'bogname')}</b></p>
  <div class="panel"><div class="a">Càlcul diferencial</div><div class="b">${sub}</div></div>
  <div class="lvl">Nivell: Batxillerat / Universitari</div>
  <div class="coverlinks">${A(BOG.web, '🌐 Web')} ${A(BOG.yt, '▶ YouTube')} ${A(BOG.ig, '📷 @matesambogdan')}</div></div>`;
}

function viewWelcome() {
  return shell('', `${coverHTML('Infinites derivades per practicar')}
  <div class="box"><div class="hd">Què trobaràs aquí?</div><div class="bd">
    <p>Les <b>100 funcions</b> del recull «Derivades de 100 funcions» de <b>Matemàtiques amb Bogdan</b>, organitzades en <b>10 blocs</b> amb un resum de fórmules, els vídeos de solució i <b>generadors aleatoris</b> que en creen de noves sense fi.</p>
    <ul><li>escriu la derivada i es comprova automàticament (accepta qualsevol forma equivalent);</li><li>guanya <b>XP</b>, puja de nivell i escala lligues al <b>rànquing</b>;</li><li>desbloqueja blocs i nivells de dificultat a mesura que encertes.</li></ul>
  </div></div>
  ${bogdanBox()}
  <div class="box lgray"><div class="hd">Comença</div><div class="bd">
    <label for="pname">Com et dius?</label>
    <div class="field"><input id="pname" maxlength="24" placeholder="El teu nom" autofocus><button class="btn" data-act="create">Començar</button></div>
  </div></div>`);
}

function profileBox() {
  const p = me(), L = levelOf(p.xp), lo = xpFor(L), hi = xpFor(L + 1), t = tierOf(p.rating);
  const acc = p.total ? Math.round(100 * p.correct / p.total) : 0;
  return `<div class="box"><div class="hd">El teu perfil <small><button class="linkbtn" style="color:#fff" data-go="players">canviar jugador</button></small></div><div class="bd">
  <div class="profile">
    <div class="badge" style="background:${t.c};color:${t.c}"><span style="color:#fff"><span class="big">${Math.round(p.rating)}</span>${esc(t.label)}</span></div>
    <div class="pname">${esc(p.name)} <small>· Nivell ${L} · ${p.xp} XP</small></div>
    <div><div class="bar" title="${p.xp - lo} / ${hi - lo} XP"><i style="width:${Math.min(100, 100 * (p.xp - lo) / (hi - lo))}%"></i></div><div class="small muted">${hi - p.xp} XP per al nivell ${L + 1}</div></div>
    <div class="stats"><span>Encerts <b>${p.correct}</b>/${p.total} (${acc}%)</span><span>Ratxa <b>${p.streak}</b> · millor <b>${p.best}</b></span><span>PDF <b>${Object.keys(p.pdf).length}</b>/100</span><span>Assoliments <b>${Object.keys(p.ach).length}</b>/${ACH.length}</span></div>
  </div></div></div>`;
}

function viewHome() {
  const p = me();
  const blocs = C.BLOCS.map(B => {
    const un = blocUnlocked(B.id), c = blocCorrect(B.id);
    return `<li><button data-bloc="${B.id}" ${un ? '' : 'disabled'}><span class="n">Bloc ${B.id}.</span><span class="ti">${esc(B.title)}</span>
      <span class="meta">${un ? `${c} encerts · nivell ${maxDiff(B.id)}` : '🔒 5 encerts al bloc ' + (B.id - 1)}</span>${starsHTML(starsOf(B.id))}</button></li>`;
  }).join('');
  const unlockedCount = C.BLOCS.filter(B => blocUnlocked(B.id)).length;
  return shell('Càlcul diferencial', `${coverHTML('Infinites derivades per practicar')}${bogdanBox()}${profileBox()}
  <div class="box gray"><div class="hd">Blocs temàtics <small>${unlockedCount}/10 desbloquejats</small></div><div class="bd"><ul class="blist">${blocs}</ul></div></div>
  <div class="box gray"><div class="hd">Modes de joc</div><div class="bd"><ul class="blist">
    <li><button data-act="mix"><span class="n">Repte</span><span class="ti">Repte mixt — barreja de tots els blocs desbloquejats</span><span class="meta">rànquing</span></button></li>
    <li><button data-act="time"><span class="n">⏱ 3 min</span><span class="ti">Contrarellotge — tipus test, tantes com puguis</span><span class="meta">rècord ${p.timeBest}</span></button></li>
    <li><button data-go="pdf"><span class="n">PDF</span><span class="ti">Les 100 funcions originals del recull</span><span class="meta">${Object.keys(p.pdf).length}/100</span></button></li>
    <li><button data-act="errors" ${p.errors.length ? '' : 'disabled'}><span class="n">Repàs</span><span class="ti">Repassar els exercicis que has fallat</span><span class="meta">${p.errors.length} pendents</span></button></li>
    <li><button data-go="ach"><span class="n">🏅</span><span class="ti">Assoliments i evolució del rànquing</span><span class="meta">${Object.keys(p.ach).length}/${ACH.length}</span></button></li>
    <li><button data-go="help"><span class="n">?</span><span class="ti">Com s'escriuen les respostes</span><span class="meta"></span></button></li>
  </ul></div></div>
  ${rankingBox()}
  <div class="box lgray"><div class="hd">Opcions</div><div class="bd small">
    <label><input type="checkbox" data-act="unlockall" ${DB.settings.unlockAll ? 'checked' : ''}> Mode lliure: desbloquejar tots els blocs i nivells</label>
    <div class="btns"><button class="btn ghost" data-act="reset">Esborrar el progrés d'aquest jugador</button></div>
  </div></div>${continuaBox()}`);
}

function rankingBox() {
  const p = me();
  const rows = [...Object.values(DB.profiles).map(x => ({ name: x.name, rating: x.rating, xp: x.xp, me: x.id === p.id, lvl: levelOf(x.xp) })), ...BOTS.map(b => ({ ...b, bot: true }))]
    .sort((a, b) => b.rating - a.rating);
  const myPos = rows.findIndex(r => r.me) + 1;
  return `<div class="box"><div class="hd">Rànquing <small>posició ${myPos} de ${rows.length}</small></div><div class="bd">
  <table class="rank"><thead><tr><th>#</th><th>Jugador</th><th>Lliga</th><th class="num">Punts</th><th class="num">Nivell</th></tr></thead><tbody>
  ${rows.map((r, i) => { const t = tierOf(r.rating); return `<tr class="${r.me ? 'me' : ''}"><td>${i + 1}</td><td>${esc(r.name)} ${r.bot ? '<span class="bot">(bot)</span>' : ''}</td><td><span class="tierdot" style="background:${t.c}"></span>${t.label}</td><td class="num">${Math.round(r.rating)}</td><td class="num">${r.bot ? '—' : r.lvl}</td></tr>`; }).join('')}
  </tbody></table>
  <div class="ladder">${TIERS.map(t => `<span style="background:${t.c}">${t.n} ${t.min || ''}${t.min ? '+' : ''}</span>`).join('')}</div>
  <p class="small muted">Els punts funcionen com un Elo: cada exercici té una puntuació segons bloc i nivell. Encertar-ne un de difícil suma molt; fallar-ne un de fàcil resta molt. Els altres jugadors d'aquest dispositiu també hi apareixen.</p>
  </div></div>`;
}

function theoryBox(B) {
  return `<div class="box"><div class="hd">${esc(B.box)}</div><div class="bd">
    ${B.intro ? `<p>${md(B.intro)}</p>` : ''}
    <div class="formulas">${B.theory.map(t => K(t, true)).join('')}</div>
    ${B.outro ? `<p>${md(B.outro)}</p>` : ''}
  </div></div>`;
}

function viewBloc() {
  const B = C.BLOCS[V.b - 1], st = bs(B.id), p = me();
  const pdfs = C.PDF.filter(x => x.bloc === B.id);
  const a = pdfs[0].n, z = pdfs[pdfs.length - 1].n;
  const names = ['', 'Bàsic', 'Mitjà', 'Avançat'];
  const cards = [1, 2, 3].map(d => {
    const un = diffUnlocked(B.id, d);
    return `<button class="card" data-play="${d}" ${un ? '' : 'disabled'}><span class="k">Nivell ${d} · ${names[d]}</span>
      <span class="s">${un ? `${st.c[d]} encerts de ${st.t[d]}` : `🔒 5 encerts al nivell ${d - 1}`}</span>
      <span class="s">${st.c[d] >= 10 ? '<span class="stars">★</span> estrella aconseguida' : `${Math.max(0, 10 - st.c[d])} per a l'estrella`}</span>
      <span class="s">≈ ${C.BASE_RATING(B.id, d)} punts</span></button>`;
  }).join('');
  return shell('Càlcul diferencial', `<h1 class="bloc">Bloc ${B.id}. ${esc(B.title)}</h1>
  ${theoryBox(B)}
  <div class="box gray"><div class="hd">Funcions ${a} – ${z} <small>del PDF original</small></div><div class="bd">
    <ol class="exlist">${pdfs.map(x => `<li><button data-pdf="${x.n - 1}"><span class="num">${x.n}.</span>${K(`\\displaystyle y=${x.f.t}`)}${p.pdf[x.id] ? '<span class="ok">✓</span>' : ''}</button></li>`).join('')}</ol>
    <p class="video">Solució en vídeo: <a href="${B.video}" target="_blank" rel="noopener">${B.videoLabel}</a></p>
    <p class="small center muted">Vídeo de ${A(BOG.yt, 'Matemàtiques amb Bogdan a YouTube')} · més exercicis a ${A(BOG.web, BOG.webT)}</p>
  </div></div>
  <div class="box gray"><div class="hd">Pràctica infinita <small>exercicis nous generats a l'atzar</small></div><div class="bd">
    <div class="grid3">${cards}</div>
  </div></div>
  <div class="btns"><button class="btn ghost" data-go="home">← Tornar a l'índex</button>${B.id < 10 && blocUnlocked(B.id + 1) ? `<button class="btn sec" data-bloc="${B.id + 1}">Bloc ${B.id + 1} →</button>` : ''}</div>`);
}

function viewPdfList() {
  const p = me();
  return shell('Càlcul diferencial', `<h1 class="bloc">Derivades de 100 funcions</h1><p class="muted">10 funcions polinòmiques, 10 racionals, 10 exponencials, 10 amb arrels, 10 logarítmiques, 20 trigonomètriques i 30 compostes. Les funcions i els vídeos són de <b>${A(BOG.web, 'Matemàtiques amb Bogdan')}</b> (${A(BOG.yt, 'canal de YouTube')}). Derivar una funció del PDF per primera vegada dona el doble d'XP.</p>
  <div class="box lgray"><div class="hd">Vídeos de les solucions</div><div class="bd"><ul>${C.VID.map(v => `<li><b>Funcions ${v.a} – ${v.z}:</b> <a href="${v.url}" target="_blank" rel="noopener">${v.url}</a></li>`).join('')}</ul></div></div>
  ${C.BLOCS.map(B => {
    const pdfs = C.PDF.filter(x => x.bloc === B.id);
    return `<div class="box gray"><div class="hd">Bloc ${B.id}. ${esc(B.title)} <small><a style="color:#fff" href="${B.video}" target="_blank" rel="noopener">vídeo ▶ ${B.videoLabel.replace('Funcions ', '')}</a></small></div><div class="bd">
      <ol class="exlist">${pdfs.map(x => `<li><button data-pdf="${x.n - 1}"><span class="num">${x.n}.</span>${K(`\\displaystyle y=${x.f.t}`)}${p.pdf[x.id] ? '<span class="ok">✓</span>' : ''}</button></li>`).join('')}</ol></div></div>`;
  }).join('')}
  ${continuaBox()}
  <div class="btns"><button class="btn ghost" data-go="home">← Tornar</button></div>`);
}

function viewAch() {
  const p = me(), h = p.hist.slice(-120);
  const mn = Math.min(...h) - 20, mx = Math.max(...h) + 20, w = 700, hh = 70;
  const pts = h.map((v, i) => `${(i / Math.max(1, h.length - 1)) * w},${hh - (v - mn) / (mx - mn) * hh}`).join(' ');
  const blocRows = C.BLOCS.map(B => { const s = bs(B.id); return `<tr><td>Bloc ${B.id}. ${esc(B.title)}</td>${[1, 2, 3].map(d => `<td class="num">${s.c[d]}/${s.t[d]}</td>`).join('')}<td>${starsHTML(starsOf(B.id))}</td></tr>`; }).join('');
  return shell('Càlcul diferencial', `<h1 class="bloc">Assoliments i estadístiques</h1>
  <div class="box"><div class="hd">Evolució dels punts de rànquing <small>${Math.round(p.rating)} · ${tierOf(p.rating).label}</small></div><div class="bd">
    ${h.length > 1 ? `<svg class="spark" viewBox="0 0 ${w} ${hh}" preserveAspectRatio="none"><polyline fill="none" stroke="#1d4e92" stroke-width="2" vector-effect="non-scaling-stroke" points="${pts}"/></svg><div class="small muted">Últims ${h.length - 1} exercicis · mínim ${Math.round(Math.min(...h))} · màxim ${Math.round(Math.max(...h))}</div>` : '<p class="muted">Encara no hi ha dades. Resol algun exercici!</p>'}
  </div></div>
  <div class="box gray"><div class="hd">Assoliments ${Object.keys(p.ach).length}/${ACH.length}</div><div class="bd"><div class="achs">
    ${ACH.map(a => `<div class="ach ${p.ach[a.id] ? 'on' : ''}"><span class="ic">${a.ic}</span><div><div class="tt">${esc(a.t)}</div><div class="dd">${esc(a.d)}</div></div></div>`).join('')}
  </div></div></div>
  <div class="box gray"><div class="hd">Encerts per bloc i nivell</div><div class="bd"><table class="rank"><thead><tr><th>Bloc</th><th class="num">N1</th><th class="num">N2</th><th class="num">N3</th><th></th></tr></thead><tbody>${blocRows}</tbody></table></div></div>
  <div class="btns"><button class="btn ghost" data-go="home">← Tornar</button></div>`);
}

function viewPlayers() {
  return shell('Càlcul diferencial', `<h1 class="bloc">Jugadors d'aquest dispositiu</h1>
  <div class="box gray"><div class="hd">Tria jugador</div><div class="bd"><ul class="blist">
  ${Object.values(DB.profiles).map(x => `<li><button data-switch="${x.id}"><span class="n">${x.id === DB.current ? '▶' : ''}</span><span class="ti">${esc(x.name)}</span><span class="meta">Nivell ${levelOf(x.xp)} · ${Math.round(x.rating)} punts · ${tierOf(x.rating).label}</span></button></li>`).join('')}
  </ul></div></div>
  <div class="box lgray"><div class="hd">Nou jugador</div><div class="bd"><div class="field"><input id="pname" maxlength="24" placeholder="Nom"><button class="btn" data-act="create">Crear</button></div></div></div>
  <div class="btns"><button class="btn ghost" data-go="home">← Tornar</button></div>`);
}

function viewHelp() {
  const rows = [
    ['6x^2 - 4x', '6x^2-4x'], ['5(x^2+1)^4*2x', '5(x^2+1)^4\\cdot 2x'], ['1/(2sqrt(x))', '\\frac{1}{2\\sqrt{x}}'], ['1/(3cbrt(x^2))  o  1/3 x^(-2/3)', '\\frac{1}{3\\sqrt[3]{x^2}}'],
    ['3e^(3x-2)', '3e^{3x-2}'], ['2^x ln(2)', '2^x\\ln 2'], ['2x/(x^2+1)', '\\frac{2x}{x^2+1}'], ['1/(x ln(3))', '\\frac{1}{x\\ln 3}'],
    ['-sin(x)', '-\\sin x'], ['1/cos^2(x)  o  1+tan^2(x)', '\\frac{1}{\\cos^2x}'], ['7sin^6(x)cos(x)', '7\\sin^6x\\cos x'],
    ['1/sqrt(1-x^2)', '\\frac{1}{\\sqrt{1-x^2}}'], ['-1/sqrt(1-x^2)', '-\\frac{1}{\\sqrt{1-x^2}}'], ['1/(1+x^2)', '\\frac{1}{1+x^2}'], ['x^x (ln(x)+1)', 'x^x(\\ln x+1)'],
  ];
  return shell('Càlcul diferencial', `<h1 class="bloc">Com s'escriuen les respostes</h1>
  <div class="box"><div class="hd">Idea</div><div class="bd"><p>Escriu la derivada ${K("y'")} en <b>qualsevol forma</b>: expandida, factoritzada, simplificada o no. La web avalua la teva expressió en molts punts del domini i la compara amb la derivada correcta, així que s'accepta <b>qualsevol forma equivalent</b>.</p>
  <p>Pots començar amb <code>y'=</code> o no. Sota la casella veuràs com s'ha interpretat el que escrius. Fixa-t'hi abans de comprovar!</p></div></div>
  <div class="box gray help"><div class="hd">Exemples</div><div class="bd"><table>${rows.map(([a, b]) => `<tr><td><code>${esc(a)}</code></td><td>${K(b)}</td></tr>`).join('')}</table>
  <p class="small muted">Compte: <code>e^2x</code> vol dir ${K('e^2\\cdot x')}. Per a ${K('e^{2x}')} escriu <code>e^(2x)</code>. I <code>1/2x</code> vol dir ${K('\\tfrac12 x')}; per a ${K('\\frac{1}{2x}')} escriu <code>1/(2x)</code>. <code>ln</code> és el logaritme neperià i <code>log</code> el decimal.</p>
  <p class="small muted">Dreceres: <b>Enter</b> comprova / passa al següent; al mode test, les tecles <b>1–4</b> trien opció; <b>H</b> mostra una pista.</p></div></div>
  <div class="btns"><button class="btn ghost" data-go="home">← Tornar</button></div>`);
}

/* ---------- Sessions de joc ---------- */
function startSession(cfg) {
  S = { ...cfg, count: 0, ok: 0, xp: 0, idx: cfg.idx || 0, errIdx: 0 };
  if (S.type === 'time') { S.timeLeft = 180; S.mode = 'test'; }
  else S.mode = DB.settings.mode || 'write';
  nextProblem();
  go({ name: 'play' });
  if (S.type === 'time') {
    timerId = setInterval(() => {
      S.timeLeft--; const el = $('#timer');
      if (el) { el.textContent = fmtT(S.timeLeft); el.classList.toggle('low', S.timeLeft <= 20); }
      if (S.timeLeft <= 0) endTimed();
    }, 1000);
  }
}
const fmtT = s => `${Math.floor(Math.max(0, s) / 60)}:${String(Math.max(0, s) % 60).padStart(2, '0')}`;
function pickMix() {
  const un = C.BLOCS.filter(B => blocUnlocked(B.id)).map(B => B.id);
  const b = un[Math.floor(Math.random() * un.length)];
  const md_ = maxDiff(b); const d = 1 + Math.floor(Math.random() * md_);
  return C.makeProblem(b, d, rnd());
}
function fromKey(k) {
  if (k.startsWith('pdf-')) return C.pdfProblem(+k.slice(4) - 1);
  const [b, d, s] = k.split(':').map(Number); return C.makeProblem(b, d, s);
}
function nextProblem() {
  let p;
  if (S.type === 'bloc') p = C.makeProblem(S.b, S.d, rnd());
  else if (S.type === 'pdf') { p = C.pdfProblem(S.idx % C.PDF.length); }
  else if (S.type === 'errors') {
    const list = me().errors; if (!list.length) { p = pickMix(); } else { p = fromKey(list[S.errIdx % list.length]); }
  } else p = pickMix();
  S.p = p; S.tries = 0; S.hint = false; S.done = false; S.result = null; S.msg = null; S.chosen = null; S.input = '';
  S.choices = null;
}
function ensureChoices() { if (!S.choices) S.choices = C.choices(S.p, rnd()); }

function viewPlay() {
  const p = S.p, B = C.BLOCS[p.bloc - 1], prof = me();
  const title = S.type === 'pdf' ? `Funció ${p.pdf} del PDF` : S.type === 'time' ? 'Contrarellotge' : S.type === 'mix' ? 'Repte mixt' : S.type === 'errors' ? 'Repàs d\'errors' : `Bloc ${p.bloc}`;
  const top = `<div class="topbar">
    <button class="btn ghost" data-act="quit">← Sortir</button>
    <b>${title}</b><span class="muted small">Bloc ${p.bloc} · ${esc(B.title)} · nivell ${p.d}</span>
    <span class="sp"></span>
    ${S.type === 'time' ? `<span class="pill timer" id="timer">${fmtT(S.timeLeft)}</span>` : ''}
    <span class="pill fire" title="Ratxa">🔥 ${prof.streak}</span>
    <span class="pill" title="Encerts d'aquesta sessió">✓ ${S.ok}/${S.count}</span>
    <span class="pill" title="XP d'aquesta sessió">+${S.xp} XP</span>
    <span class="pill" title="Punts de rànquing"><span class="tierdot" style="background:${tierOf(prof.rating).c}"></span>${Math.round(prof.rating)}</span>
  </div>`;
  const modeSeg = S.type === 'time' ? '' : `<div class="seg" role="group" aria-label="Mode de resposta">
    <button data-mode="write" class="${S.mode === 'write' ? 'on' : ''}" ${S.done || S.tries ? 'disabled' : ''}>Escriure</button>
    <button data-mode="test" class="${S.mode === 'test' ? 'on' : ''}" ${S.done || S.tries ? 'disabled' : ''}>Test (×0,6 XP)</button></div>`;
  let body = '';
  if (S.mode === 'write') {
    body = `<div class="answer"><label for="ans">La teva derivada <span class="muted small">(qualsevol forma equivalent és vàlida)</span></label>
      <div class="inrow"><span class="pre">${K("y'=")}</span><input id="ans" autocomplete="off" autocapitalize="off" spellcheck="false" value="${esc(S.input)}" ${S.done ? 'disabled' : ''} placeholder="p. ex. 6x*cos(3x^2) - 1/x"></div>
      <div class="preview" id="preview"><span class="err">Aquí veuràs com s'interpreta el que escrius.</span></div>
      ${S.done ? '' : `<div class="keys">${KEYS.map((k, i) => `<button data-key="${i}" tabindex="-1">${k[0]}</button>`).join('')}</div>`}
    </div>`;
  } else {
    ensureChoices();
    body = `<div class="opts">${S.choices.map((o, i) => {
      let cls = 'opt'; if (S.done) { if (o.correct) cls += ' right'; else if (S.chosen === i) cls += ' wrong'; }
      return `<button class="${cls}" data-opt="${i}" ${S.done ? 'disabled' : ''}><span class="k">${i + 1}</span>${K("\\displaystyle " + o.t)}</button>`;
    }).join('')}</div>`;
  }
  let fb = '';
  if (p.note) fb += `<div class="fb info">${md(p.note)}</div>`;
  if (S.hint && !S.done) fb += `<div class="fb info"><span class="h">Pista:</span> ${K(p.h || B.theory[1] || B.theory[0])}</div>`;
  if (S.msg && !S.done) fb += `<div class="fb bad"><span class="h">${esc(S.msg)}</span></div>`;
  if (S.done) {
    const r = S.result;
    fb += `<div class="fb ${r.ok ? 'ok' : 'bad'} popin"><div class="h">${r.ok ? `Correcte! +${r.xp} XP` : r.gaveUp ? 'Solució' : 'No és correcte'}</div>
      ${r.userTex && !r.ok ? `<div class="small">La teva resposta: ${K(r.userTex)}</div>` : ''}
      <div class="sol">${r.ok && S.mode === 'write' ? '<span class="small muted">Una forma de la solució:</span>' : '<span class="small muted">Solució:</span>'} ${K(p.solT, true)}</div>
      <div class="delta">Punts de rànquing: ${r.dr >= 0 ? '+' : ''}${r.dr.toFixed(1)} → ${Math.round(prof.rating)} · ${tierOf(prof.rating).label}${r.ok && r.mult > 1 ? ` · bonus de ratxa ×${r.mult.toFixed(1)}` : ''}${p.hint ? '' : ''}</div>
      ${p.gen !== 'pdf' && !r.ok ? '' : ''}
      ${p.pdf ? `<div class="small">Resolució en vídeo de Matemàtiques amb Bogdan: <a href="${B.video}" target="_blank" rel="noopener">${B.videoLabel}</a></div>` : `<div class="small">Vols veure derivades com aquesta resoltes? Vídeo del bloc a ${A(B.video, 'Matemàtiques amb Bogdan')} · ${A(BOG.yt, 'canal de YouTube')}</div>`}
    </div>`;
  }
  const actions = S.done
    ? `<div class="btns"><button class="btn" data-act="next" id="nextbtn">Següent →</button>${!S.result.ok && !S.result.gaveUp && S.mode === 'write' ? '' : ''}</div>`
    : `<div class="btns">${S.mode === 'write' ? `<button class="btn" data-act="check">Comprovar</button>` : ''}
       <button class="btn sec" data-act="hint" ${S.hint ? 'disabled' : ''}>Pista (−50% XP)</button>
       <button class="btn ghost" data-act="giveup">Veure la solució</button>
       ${S.mode === 'write' ? `<span class="small muted" style="align-self:center">Intent ${S.tries + 1} de 2</span>` : ''}</div>`;
  return shell(`Bloc ${p.bloc}. ${esc(B.title)}`, `${top}
  <div class="box gray"><div class="hd">Exercici ${S.count + (S.done ? 0 : 1)} <small>≈ ${p.rating} punts</small></div><div class="bd">
    <div style="display:flex;justify-content:flex-end">${modeSeg}</div>
    <div class="problem">${K(p.intT, true)}</div>
    ${body}${fb}${actions}
  </div></div>
  <details class="theory"><summary>Fórmules del bloc ${p.bloc}</summary>${theoryBox(B)}</details>`);
}
const KEYS = [['x²', '^2', 0], ['xⁿ', '^()', -1], ['√', 'sqrt()', -1], ['∛', 'cbrt()', -1], ['a/b', '/', 0], ['( )', '()', -1], ['ln', 'ln()', -1], ['eˣ', 'e^()', -1], ['sin', 'sin()', -1], ['cos', 'cos()', -1], ['tan', 'tan()', -1], ['arcsin', 'arcsin()', -1], ['arccos', 'arccos()', -1], ['arctan', 'arctan()', -1], ['π', 'pi', 0]];

function afterPlayRender() {
  const inp = $('#ans');
  if (inp) {
    const upd = () => {
      S.input = inp.value; const pv = $('#preview'); if (!pv) return;
      if (!inp.value.trim()) { pv.innerHTML = '<span class="err">Aquí veuràs com s\'interpreta el que escrius.</span>'; return; }
      try { const r = C.parseUser(inp.value); pv.innerHTML = `<span class="lab">Interpretat:</span>${K(r.tex)}`; }
      catch (e) { pv.innerHTML = `<span class="err">${esc(e.message)}</span>`; }
    };
    inp.addEventListener('input', upd);
    upd();
    if (!S.done) { inp.focus(); inp.setSelectionRange(inp.value.length, inp.value.length); }
  }
  if (S.done) { const nb = $('#nextbtn'); if (nb) nb.focus(); }
}

function insertKey(i) {
  const inp = $('#ans'); if (!inp) return;
  const [, txt, off] = KEYS[i];
  const a = inp.selectionStart, b = inp.selectionEnd, v = inp.value;
  inp.value = v.slice(0, a) + txt + v.slice(b);
  const pos = a + txt.length + off;
  inp.focus(); inp.setSelectionRange(pos, pos);
  inp.dispatchEvent(new Event('input'));
}

function doCheck() {
  const inp = $('#ans'); if (!inp || S.done) return;
  S.input = inp.value;
  const r = C.checkAnswer(S.p, inp.value);
  if (r.status === 'error') { S.msg = 'No t\'he entès: ' + r.msg; render(); return; }
  S.tries++;
  if (r.status === 'ok') return finishProblem(true, { userTex: r.tex });
  if (S.tries < 2) { S.msg = r.msg || 'Encara no. Revisa-ho: et queda un intent.'; render(); return; }
  finishProblem(false, { userTex: r.tex });
}
function doChoose(i) {
  if (S.done) return; S.chosen = i; S.tries = 1;
  finishProblem(S.choices[i].correct, {});
}
function finishProblem(ok, extra) {
  const p = S.p, prof = me();
  const oldLevel = levelOf(prof.xp), oldTier = tierOf(prof.rating);
  // Elo
  const E = 1 / (1 + Math.pow(10, (p.rating - prof.rating) / 400));
  const Kf = prof.total < 25 ? 48 : 32;
  let dr = ok ? Kf * (1 - E) : -Kf * E;
  if (ok && S.mode === 'test') dr *= 0.6;
  if (ok && S.hint) dr *= 0.5;
  if (ok && S.tries > 1) dr *= 0.6;
  if (S.type === 'time' && !ok) dr *= 0.5;
  prof.rating = Math.max(100, prof.rating + dr);
  // estadístiques
  const st = bs(p.bloc);
  prof.total++; st.t[p.d]++;
  let xp = 0, mult = 1;
  if (ok) {
    prof.correct++; st.c[p.d]++; prof.streak++; prof.best = Math.max(prof.best, prof.streak);
    if (p.d === 3) prof.d3 = (prof.d3 || 0) + 1;
    mult = 1 + Math.min(prof.streak - 1, 10) * 0.1;
    xp = [0, 10, 20, 35][p.d] * (1 + 0.1 * (p.bloc - 1));
    if (S.mode === 'test') xp *= 0.6;
    if (S.hint) xp *= 0.5;
    if (S.tries > 1) xp *= 0.5;
    xp *= mult;
    if (p.pdf && !prof.pdf[p.key]) xp *= 2;
    xp = Math.max(1, Math.round(xp));
    prof.xp += xp; S.xp += xp; S.ok++;
    if (p.pdf) prof.pdf[p.key] = 1;
    const ei = prof.errors.indexOf(p.key); if (ei >= 0) prof.errors.splice(ei, 1);
  } else {
    prof.streak = 0;
    if (!prof.errors.includes(p.key)) { prof.errors.push(p.key); if (prof.errors.length > 150) prof.errors.shift(); }
    if (S.type === 'errors') S.errIdx++;
  }
  prof.hist.push(Math.round(prof.rating)); if (prof.hist.length > 400) prof.hist.shift();
  S.count++; S.done = true; S.msg = null;
  S.result = { ok, xp, dr, mult, gaveUp: !!extra.gaveUp, userTex: extra.userTex };
  save();
  const nl = levelOf(prof.xp); if (nl > oldLevel) toast(`⬆️ Has pujat al <b>nivell ${nl}</b>!`, true);
  const nt = tierOf(prof.rating); if (nt.label !== oldTier.label) { const up = nt.i > oldTier.i || (nt.i === oldTier.i && nt.div.length < oldTier.div.length); toast(up ? `🏅 Has pujat a <b>${nt.label}</b>` : `Has baixat a ${nt.label}`, up); }
  // nous desbloquejos
  if (ok && st.c[p.d] === 5 && p.d < 3 && !DB.settings.unlockAll) toast(`🔓 Nivell ${p.d + 1} del bloc ${p.bloc} desbloquejat`);
  if (ok && blocCorrect(p.bloc) === 5 && p.bloc < 10 && !DB.settings.unlockAll) toast(`🔓 Bloc ${p.bloc + 1} desbloquejat: ${C.BLOCS[p.bloc].title}`);
  if (ok && st.c[p.d] === 10) toast(`⭐ Estrella al bloc ${p.bloc}, nivell ${p.d}`, true);
  checkAch();
  if (S.type === 'time') {
    if (!ok) S.timeLeft = Math.max(0, S.timeLeft - 5);
    render();
    setTimeout(() => { if (S && S.type === 'time' && V.name === 'play' && S.done && S.timeLeft > 0) { nextProblem(); render(); } }, ok ? 650 : 1500);
    return;
  }
  render();
}
function endTimed() {
  if (timerId) { clearInterval(timerId); timerId = null; }
  const prof = me(); const rec = S.ok > prof.timeBest;
  if (rec) prof.timeBest = S.ok;
  save(); checkAch();
  V = { name: 'summary', rec }; render();
}
function viewSummary() {
  return shell('Contrarellotge', `<h1 class="bloc">Temps!</h1><div class="box"><div class="hd">Resultat</div><div class="bd summary">
    <div class="big">${S.ok}</div><div>encerts de ${S.count} en 3 minuts · +${S.xp} XP</div>
    <p>${V.rec ? '🎉 <b>Nou rècord personal!</b>' : `Rècord: ${me().timeBest}`}</p>
    <div class="btns" style="justify-content:center"><button class="btn" data-act="time">Tornar a jugar</button><button class="btn ghost" data-go="home">Índex</button></div>
  </div></div>${continuaBox()}`);
}

/* ---------- Esdeveniments ---------- */
function bind() {
  document.querySelectorAll('[data-go]').forEach(el => el.addEventListener('click', e => { e.preventDefault(); go({ name: el.dataset.go }); }));
  document.querySelectorAll('[data-bloc]').forEach(el => el.addEventListener('click', () => go({ name: 'bloc', b: +el.dataset.bloc })));
  document.querySelectorAll('[data-play]').forEach(el => el.addEventListener('click', () => startSession({ type: 'bloc', b: V.b, d: +el.dataset.play })));
  document.querySelectorAll('[data-pdf]').forEach(el => el.addEventListener('click', () => startSession({ type: 'pdf', idx: +el.dataset.pdf })));
  document.querySelectorAll('[data-switch]').forEach(el => el.addEventListener('click', () => { DB.current = el.dataset.switch; save(); go({ name: 'home' }); }));
  document.querySelectorAll('[data-mode]').forEach(el => el.addEventListener('click', () => { S.mode = el.dataset.mode; DB.settings.mode = S.mode; save(); render(); }));
  document.querySelectorAll('[data-key]').forEach(el => el.addEventListener('mousedown', e => { e.preventDefault(); insertKey(+el.dataset.key); }));
  document.querySelectorAll('[data-opt]').forEach(el => el.addEventListener('click', () => doChoose(+el.dataset.opt)));
  document.querySelectorAll('[data-act]').forEach(el => {
    const act = el.dataset.act;
    const evt = el.type === 'checkbox' ? 'change' : 'click';
    el.addEventListener(evt, () => {
      if (act === 'create') { const v = ($('#pname').value || '').trim(); if (!v) { $('#pname').focus(); return; } newProfile(v); go({ name: 'home' }); }
      else if (act === 'mix') startSession({ type: 'mix' });
      else if (act === 'time') startSession({ type: 'time' });
      else if (act === 'errors') startSession({ type: 'errors' });
      else if (act === 'quit') { const back = S.type === 'bloc' ? { name: 'bloc', b: S.b } : S.type === 'pdf' ? { name: 'pdf' } : { name: 'home' }; S = null; go(back); }
      else if (act === 'check') doCheck();
      else if (act === 'hint') { S.hint = true; render(); }
      else if (act === 'giveup') { S.tries = Math.max(S.tries, 1); finishProblem(false, { gaveUp: true }); }
      else if (act === 'next') { if (S.type === 'pdf') S.idx++; nextProblem(); render(); }
      else if (act === 'unlockall') { DB.settings.unlockAll = el.checked; save(); render(); }
      else if (act === 'reset') {
        if (confirm('Segur que vols esborrar tot el progrés de ' + me().name + '?')) { const n = me().name; delete DB.profiles[DB.current]; newProfile(n); go({ name: 'home' }); }
      }
    });
  });
  const pn = $('#pname'); if (pn) pn.addEventListener('keydown', e => { if (e.key === 'Enter') document.querySelector('[data-act="create"]').click(); });
}
document.addEventListener('keydown', e => {
  if (V.name !== 'play' || !S) return;
  const inInput = e.target && e.target.id === 'ans';
  if (e.key === 'Enter') {
    if (S.done && S.type !== 'time') { e.preventDefault(); if (S.type === 'pdf') S.idx++; nextProblem(); render(); }
    else if (inInput) { e.preventDefault(); doCheck(); }
    return;
  }
  if (inInput) return;
  if (!S.done && S.mode === 'test' && /^[1-4]$/.test(e.key) && S.choices && S.choices[+e.key - 1]) doChoose(+e.key - 1);
  if (!S.done && (e.key === 'h' || e.key === 'H')) { S.hint = true; render(); }
});

render();
})();
