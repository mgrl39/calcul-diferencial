/* =========================================================================
   Derivades — motor: racionals, polinomis, generadors i comprovació
   ========================================================================= */
(function (root) {
'use strict';

/* ---------- RNG amb llavor ---------- */
function rng(seed) {
  let a = seed >>> 0;
  const next = () => {
    a = (a + 0x6D2B79F5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const R = {
    f: next,
    i: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
    nz: (lo, hi) => { let v; do { v = R.i(lo, hi); } while (v === 0); return v; },
    pick: arr => arr[Math.floor(next() * arr.length)],
    sg: () => (next() < 0.5 ? -1 : 1),
  };
  return R;
}

/* ---------- Racionals ---------- */
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) { [a, b] = [b, a % b]; } return a || 1; };
class Q {
  constructor(n, d = 1) { if (d < 0) { n = -n; d = -d; } const g = gcd(n, d); this.n = n / g; this.d = d / g; }
  add(o) { o = q(o); return new Q(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { o = q(o); return this.add(o.neg()); }
  mul(o) { o = q(o); return new Q(this.n * o.n, this.d * o.d); }
  div(o) { o = q(o); return new Q(this.n * o.d, this.d * o.n); }
  neg() { return new Q(-this.n, this.d); }
  abs() { return new Q(Math.abs(this.n), this.d); }
  get z() { return this.n === 0; }
  get v() { return this.n / this.d; }
}
const q = (n, d) => (n instanceof Q ? n : new Q(n, d === undefined ? 1 : d));
const fracE = c => { c = q(c); return c.d === 1 ? `(${c.n})` : `(${c.n}/${c.d})`; };

/* ---------- Termes: c · N / D ---------- */
// N, D: {t: tex, e: expr} o null
const T = (c, N, D) => ({ c: q(c), N: N || null, D: D || null });
const needsDot = s => /^[0-9.]/.test(s);
// té una suma/resta al nivell superior? (llavors cal parèntesi si hi ha un coeficient davant)
function topSum(s) {
  let dep = 0;
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    if (ch === '{' || ch === '(') dep++;
    else if (ch === '}' || ch === ')') dep--;
    else if ((ch === '+' || ch === '-') && dep === 0 && i > 0) return true;
  }
  return false;
}
const wrapIf = (t, cond) => (cond && topSum(t) ? LP(t) : t);
function termBody(a, N, D, neg) {
  if (!D && a.d === 1) {
    if (!N) return String(a.n);
    const Nt = wrapIf(N.t, a.n !== 1 || neg);
    if (a.n === 1) return Nt;
    return a.n + (needsDot(Nt) ? '\\cdot ' : '') + Nt;
  }
  const Nt = N ? wrapIf(N.t, a.n !== 1) : '';
  const num = !N ? String(a.n) : (a.n === 1 ? Nt : a.n + (needsDot(Nt) ? '\\cdot ' : '') + Nt);
  let den = a.d === 1 ? '' : String(a.d);
  if (D) { const Dt = wrapIf(D.t, !!den); den += (den && needsDot(Dt) ? '\\cdot ' : (den ? '\\,' : '')) + Dt; }
  return `\\frac{${num}}{${den}}`;
}
function S(terms) {
  terms = terms.filter(t => !t.c.z);
  if (!terms.length) return { t: '0', e: '0', terms };
  let t = '', e = '';
  terms.forEach((tm, i) => {
    const neg = tm.c.n < 0;
    const body = termBody(tm.c.abs(), tm.N, tm.D, neg);
    t += i === 0 ? (neg ? '-' : '') + body : (neg ? ' - ' : ' + ') + body;
    let ex = fracE(tm.c);
    if (tm.N) ex += `*(${tm.N.e})`;
    if (tm.D) ex += `/(${tm.D.e})`;
    e += (i ? '+' : '') + ex;
  });
  return { t, e, terms };
}

/* ---------- Peces habituals ---------- */
const E = (t, e) => ({ t, e });
const LP = s => `\\left(${s}\\right)`;
function X(k, v) {
  v = v || E('x', 'x');
  const k_ = q(k);
  if (k_.n === k_.d) return v;
  const ee = `(${v.e})^(${k_.n}/${k_.d})`;
  if (k_.d > 1 && k_.n > 0 && v.t === 'x') return E(`${k_.d === 2 ? '\\sqrt' : `\\sqrt[${k_.d}]`}{${k_.n === 1 ? 'x' : `x^{${k_.n}}`}}`, ee);
  const exT = k_.d === 1 ? String(k_.n) : `\\frac{${k_.n}}{${k_.d}}`;
  const base = v.t.length > 1 ? LP(v.t) : v.t;
  return E(`${base}^{${exT}}`, ee);
}
// terme amb potència de x (posa exponents negatius al denominador)
function XT(c, p, extra) {
  p = q(p);
  if (p.z) return T(c, extra || null);
  if (p.n > 0) {
    const xp = X(p);
    return T(c, extra ? E(xp.t + extra.t, `(${xp.e})*(${extra.e})`) : xp);
  }
  return T(c, extra || null, X(p.neg()));
}

/* ---------- Polinomis (array de Q, índex = grau) ---------- */
const P = arr => { const p = arr.map(v => q(v)); while (p.length > 1 && p[p.length - 1].z) p.pop(); return p; };
const pAdd = (a, b) => P(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] || q(0)).add(b[i] || q(0))));
const pMul = (a, b) => { const r = Array(a.length + b.length - 1).fill(0).map(() => q(0)); a.forEach((x, i) => b.forEach((y, j) => { r[i + j] = r[i + j].add(x.mul(y)); })); return P(r); };
const pScale = (a, c) => P(a.map(x => x.mul(c)));
const pDer = a => P(a.length < 2 ? [0] : a.slice(1).map((x, i) => x.mul(i + 1)));
const lin = (a, b) => P([b, a]); // a x + b
const pTerms = (a, v) => { const out = []; for (let k = a.length - 1; k >= 0; k--) if (!a[k].z) out.push(T(a[k], k ? X(k, v) : null)); return out; };
const pS = (a, v) => S(pTerms(a, v));
const pT = (a, v) => pS(a, v).t;
const pE = (a, v) => `(${pS(a, v).e})`;
const pTE = (a, v) => E(pT(a, v), pE(a, v));
const pDeg = a => a.length - 1;
const pContent = a => a.reduce((g, c) => gcd(g, c.n), 0) || 1;
const isMono = a => a.filter(c => !c.z).length === 1;
const isZero = a => a.every(c => c.z);
function randPoly(R, deg, lead, opts) {
  opts = opts || {};
  for (let t = 0; t < 30; t++) {
    const p = P(Array.from({ length: deg + 1 }, (_, i) => (i === deg ? (lead || R.nz(-5, 5)) : (R.f() < (opts.dens || 0.65) ? R.i(-(opts.max || 6), opts.max || 6) : 0))));
    if (pDeg(p) === deg && p.filter(c => !c.z).length >= (opts.minTerms || 2)) return p;
  }
  return P([R.nz(1, 5), ...Array(deg - 1).fill(0), lead || 1]);
}

// composició amb parèntesis si cal
const par = te => (/[+\-]/.test(te.t) ? E(LP(te.t), te.e) : te);
const powE = (te, n) => { // (te)^n, n Q
  n = q(n);
  if (n.n === 1 && n.d === 1) return par(te);
  const b = /^[0-9a-z]$/.test(te.t) ? te.t : LP(te.t);
  const nt = n.d === 1 ? String(n.n) : `\\frac{${n.n}}{${n.d}}`;
  return E(`${b}^{${nt}}`, `(${te.e})^(${n.n}/${n.d})`);
};
const sqrtE = te => E(`\\sqrt{${te.t}}`, `sqrt(${te.e})`);
const cbrtE = te => E(`\\sqrt[3]{${te.t}}`, `cbrt(${te.e})`);
const FN = { sin: ['\\sin', 'sin'], cos: ['\\cos', 'cos'], tan: ['\\tan', 'tan'], cot: ['\\cot', 'cot'], ln: ['\\ln', 'log'], arcsin: ['\\arcsin', 'asin'], arccos: ['\\arccos', 'acos'], arctan: ['\\arctan', 'atan'] };
const fn = (name, te, n) => {
  const [tt, ee] = FN[name];
  const pw = n && n !== 1 ? `^{${n}}` : '';
  const ex_ = `${ee}(${te.e})`;
  return E(`${tt}${pw}${LP(te.t)}`, n && n !== 1 ? `(${ex_})^(${n})` : ex_);
};
const ex = te => E(`e^{${te.t}}`, `exp(${te.e})`);
const mulE = (...ps) => E(ps.map((p, i) => (i && /^[0-9x]/.test(p.t) ? '\\cdot ' : '') + p.t).join(''), ps.map(p => `(${p.e})`).join('*'));
const fracTE = (n, d) => E(`\\frac{${n.t}}{${d.t}}`, `(${n.e})/(${d.e})`);
const xE = E('x', 'x');
const kx = (k, b) => pTE(lin(k, b || 0));
const lnA = a => E(`\\ln ${a}`, `log(${a})`);
const t1 = (t, e) => T(1, E(t, e));

// terme  c · poly · rest / D   (si poly és un monomi, s'hi integra el coeficient)
function factorT(poly, rest, c, D) {
  c = q(c === undefined ? 1 : c);
  const nz = poly.map((v, i) => [v, i]).filter(([v]) => !v.z);
  if (nz.length === 1) {
    const [v, i] = nz[0]; const xp = i ? X(i) : null;
    const N = xp && rest ? mulE(xp, rest) : (xp || rest);
    return T(c.mul(v), N, D);
  }
  const content = q(pContent(poly)) .mul(poly[poly.length - 1].n < 0 ? -1 : 1);
  const pp = content.n === 1 ? poly : pScale(poly, q(1).div(content));
  const pe = rest ? E(LP(pT(pp)), pE(pp)) : pTE(pp);
  return T(c.mul(content), rest ? mulE(pe, rest) : pe, D);
}

/* ---------- Blocs (format del recull de Matemàtiques amb Bogdan) ---------- */
const VID = [
  { url: 'https://www.youtube.com/watch?v=EzAR4AKFFBQ', a: 1, z: 30 },
  { url: 'https://www.youtube.com/watch?v=aQQ6iSA1t_k', a: 31, z: 60 },
  { url: 'https://www.youtube.com/watch?v=KexJR3MduQk', a: 61, z: 100 },
];
const BLOCS = [
  { id: 1, title: 'Funcions polinòmiques', vid: 0, box: 'Derivades bàsiques: constants, potències i sumes',
    theory: ['(k)\'=0', '(x^n)\'=n\\,x^{n-1}', '(k\\,f(x))\'=k\\,f\'(x)', '(f(x)\\pm g(x))\'=f\'(x)\\pm g\'(x)', '\\left([f(x)]^n\\right)\'=n\\,[f(x)]^{n-1}\\,f\'(x)'],
    outro: 'L\'última fórmula és la <b>regla de la cadena</b> per a potències: no t\'oblidis de multiplicar per la derivada de dins.' },
  { id: 2, title: 'Funcions racionals', vid: 0, box: 'Derivada d\'un quocient',
    theory: ['\\left(\\frac{f(x)}{g(x)}\\right)\'=\\frac{f\'(x)\\,g(x)-f(x)\\,g\'(x)}{[g(x)]^2}', '\\left(\\frac{1}{x}\\right)\'=-\\frac{1}{x^2}', '\\left(\\frac{k}{x^n}\\right)\'=(k\\,x^{-n})\'=-\\frac{n\\,k}{x^{n+1}}', '\\left(\\frac{1}{g(x)}\\right)\'=-\\frac{g\'(x)}{[g(x)]^2}'],
    outro: 'Si el denominador és una potència de $x$, sovint és més ràpid escriure-la amb exponent negatiu.' },
  { id: 3, title: 'Funcions exponencials', vid: 0, box: 'Derivades d\'exponencials i del producte',
    theory: ['(e^x)\'=e^x', '\\left(e^{f(x)}\\right)\'=f\'(x)\\,e^{f(x)}', '(a^x)\'=a^x\\ln a', '\\left(a^{f(x)}\\right)\'=f\'(x)\\,a^{f(x)}\\ln a', '(f(x)\\,g(x))\'=f\'(x)\\,g(x)+f(x)\\,g\'(x)'] },
  { id: 4, title: 'Funcions amb arrels', vid: 1, box: 'Derivades d\'arrels',
    intro: 'Tota arrel es pot escriure com una potència d\'exponent fraccionari: $\\sqrt[n]{x^m}=x^{m/n}$.',
    theory: ['(\\sqrt{x})\'=\\frac{1}{2\\sqrt{x}}', '\\left(\\sqrt{f(x)}\\right)\'=\\frac{f\'(x)}{2\\sqrt{f(x)}}', '\\left(\\sqrt[n]{x^m}\\right)\'=\\left(x^{\\frac{m}{n}}\\right)\'=\\frac{m}{n}\\,x^{\\frac{m}{n}-1}', '\\left(\\sqrt[n]{f(x)}\\right)\'=\\frac{f\'(x)}{n\\sqrt[n]{[f(x)]^{n-1}}}'] },
  { id: 5, title: 'Funcions logarítmiques', vid: 1, box: 'Derivades de logaritmes',
    theory: ['(\\ln x)\'=\\frac{1}{x}', '(\\ln f(x))\'=\\frac{f\'(x)}{f(x)}', '(\\log_a x)\'=\\frac{1}{x\\ln a}', '(\\log_a f(x))\'=\\frac{f\'(x)}{f(x)\\ln a}'],
    outro: 'Propietats útils abans de derivar: $\\ln(a\\,b)=\\ln a+\\ln b$, $\\ln\\frac{a}{b}=\\ln a-\\ln b$, $\\ln(a^n)=n\\ln a$.' },
  { id: 6, title: 'Funcions trigonomètriques', vid: 1, box: 'Derivades trigonomètriques',
    theory: ['(\\sin x)\'=\\cos x', '(\\cos x)\'=-\\sin x', '(\\tan x)\'=\\frac{1}{\\cos^2x}=1+\\tan^2x', '(\\sin f(x))\'=f\'(x)\\cos f(x)', '(\\cos f(x))\'=-f\'(x)\\sin f(x)', '(\\tan f(x))\'=\\frac{f\'(x)}{\\cos^2f(x)}', '(\\sin^n x)\'=n\\sin^{n-1}x\\,\\cos x'] },
  { id: 7, title: 'Funcions arc-trigonomètriques', vid: 2, box: 'Derivades de les funcions inverses',
    theory: ['(\\arcsin x)\'=\\frac{1}{\\sqrt{1-x^2}}', '(\\arccos x)\'=-\\frac{1}{\\sqrt{1-x^2}}', '(\\arctan x)\'=\\frac{1}{1+x^2}', '(\\arcsin f(x))\'=\\frac{f\'(x)}{\\sqrt{1-[f(x)]^2}}', '(\\arccos f(x))\'=-\\frac{f\'(x)}{\\sqrt{1-[f(x)]^2}}', '(\\arctan f(x))\'=\\frac{f\'(x)}{1+[f(x)]^2}'] },
  { id: 8, title: 'Compostes I: potències i logaritmes', vid: 2, box: 'Regla de la cadena',
    intro: 'Per derivar una funció composta, derivem la de fora (deixant igual la de dins) i multipliquem per la derivada de la de dins:',
    theory: ['(f(g(x)))\'=f\'(g(x))\\cdot g\'(x)', '\\left([f(x)]^n\\right)\'=n\\,[f(x)]^{n-1}f\'(x)', '(\\ln^n f(x))\'=n\\ln^{n-1}f(x)\\cdot\\frac{f\'(x)}{f(x)}', '(\\tan^n f(x))\'=n\\tan^{n-1}f(x)\\cdot\\frac{f\'(x)}{\\cos^2 f(x)}'] },
  { id: 9, title: 'Compostes II: trigonomètriques i exponencials', vid: 2, box: 'Cadenes de més d\'un pas',
    intro: 'Si hi ha diverses funcions encaixades, la regla de la cadena s\'aplica tantes vegades com calgui, de fora cap a dins:',
    theory: ['(f(g(h(x))))\'=f\'(g(h(x)))\\cdot g\'(h(x))\\cdot h\'(x)', '\\left(e^{\\sin f(x)}\\right)\'=f\'(x)\\cos f(x)\\,e^{\\sin f(x)}', '(\\cos(\\sin x))\'=-\\sin(\\sin x)\\cdot\\cos x', '\\left(\\sin\\sqrt{f(x)}\\right)\'=\\cos\\sqrt{f(x)}\\cdot\\frac{f\'(x)}{2\\sqrt{f(x)}}'] },
  { id: 10, title: 'Compostes III: productes, quocients i potències', vid: 2, box: 'Combinar regles',
    theory: ['(f\\,g)\'=f\'g+f\\,g\'', '\\left(\\frac{f}{g}\\right)\'=\\frac{f\'g-f\\,g\'}{g^2}', '\\left(f(x)^{g(x)}\\right)\'=f(x)^{g(x)}\\left(g\'(x)\\ln f(x)+g(x)\\frac{f\'(x)}{f(x)}\\right)', '(x^x)\'=x^x(\\ln x+1)'],
    outro: 'Per a funcions del tipus $f(x)^{g(x)}$ es pot fer <b>derivació logarítmica</b>: pren $\\ln$ a banda i banda, $\\ln y=g(x)\\ln f(x)$, i deriva.' },
];
BLOCS.forEach(B => { B.video = VID[B.vid].url; B.videoLabel = `Funcions ${VID[B.vid].a} – ${VID[B.vid].z}`; });

/* ---------- Les 100 funcions del PDF ---------- */
const PDF = [
  // Bloc 1 · polinòmiques (1-10)
  { f: E('2', '2'), D: [], dom: [-2, 2], wr: [[T(2)], [T(1)], [T(2, xE)]] },
  { f: E('2x-3', '2x-3'), D: [T(2)], dom: [-2, 2], wr: [[T(2, xE)], [T(-3)], [T(2), T(-3)]] },
  { f: E('-5x^{2}-2x+1', '-5x^2-2x+1'), D: [T(-10, xE), T(-2)], wr: [[T(-10, xE), T(-2), T(1)], [T(-5, xE), T(-2)]] },
  { f: E('-7x^{3}-2x^{2}+10x-2', '-7x^3-2x^2+10x-2'), D: [T(-21, X(2)), T(-4, xE), T(10)], wr: [[T(-21, X(2)), T(-4, xE), T(10), T(-2)]] },
  { f: E('10x^{2}-3x^{3}-2', '10x^2-3x^3-2'), D: [T(20, xE), T(-9, X(2))], wr: [[T(20, xE), T(-9, X(2)), T(-2)]] },
  { f: E('(10x^{2}-3x)^{5}', '(10x^2-3x)^5'), D: [T(5, E('(10x^{2}-3x)^{4}(20x-3)', '(10x^2-3x)^4*(20x-3)'))], wr: [[T(5, E('(10x^{2}-3x)^{4}', '(10x^2-3x)^4'))]] },
  { f: E('(x-1)^{10}', '(x-1)^10'), D: [T(10, E('(x-1)^{9}', '(x-1)^9'))], wr: [[T(10, X(9))], [T(9, E('(x-1)^{9}', '(x-1)^9'))]] },
  { f: E('(2x-2)^{17}+(5x^{2}+2)^{3}', '(2x-2)^17+(5x^2+2)^3'), D: [T(34, E('(2x-2)^{16}', '(2x-2)^16')), T(30, E('x(5x^{2}+2)^{2}', 'x*(5x^2+2)^2'))], wr: [[T(17, E('(2x-2)^{16}', '(2x-2)^16')), T(3, E('(5x^{2}+2)^{2}', '(5x^2+2)^2'))]] },
  { f: E('-7x^{2}-3x+3', '-7x^2-3x+3'), D: [T(-14, xE), T(-3)], wr: [[T(-14, xE), T(-3), T(3)]] },
  { f: E('-3(x^{2}+2x+1)^{4}', '-3(x^2+2x+1)^4'), D: [T(-12, E('(x^{2}+2x+1)^{3}(2x+2)', '(x^2+2x+1)^3*(2x+2)'))], wr: [[T(-12, E('(x^{2}+2x+1)^{3}', '(x^2+2x+1)^3'))]] },
  // Bloc 2 · racionals (11-20)
  { f: E('\\frac{x}{x+1}', 'x/(x+1)'), D: [T(1, null, E('(x+1)^{2}', '(x+1)^2'))], dom: [0, 3], wr: [[T(1)], [T(-1, null, E('(x+1)^{2}', '(x+1)^2'))]] },
  { f: E('\\frac{-2}{x}', '-2/x'), D: [T(2, null, X(2))], dom: [0.4, 3], wr: [[T(-2, null, X(2))]] },
  { f: E('\\frac{x^{2}}{x-1}', 'x^2/(x-1)'), D: [T(1, E('x^{2}-2x', 'x^2-2x'), E('(x-1)^{2}', '(x-1)^2'))], dom: [1.3, 4], wr: [[T(2, xE)]] },
  { f: E('\\frac{2x+3}{x^{2}-2x}', '(2x+3)/(x^2-2x)'), D: [T(1, E('-2x^{2}-6x+6', '-2x^2-6x+6'), E('(x^{2}-2x)^{2}', '(x^2-2x)^2'))], dom: [0.3, 1.7], wr: [[T(2, null, E('2x-2', '2x-2'))]] },
  { f: E('\\frac{x^{2}-1}{x^{3}}', '(x^2-1)/x^3'), D: [T(1, E('3-x^{2}', '3-x^2'), E('x^{4}', 'x^4'))], dom: [0.4, 3], wr: [[T(2, null, E('3x', '3x'))]] },
  { f: E('\\frac{2x-1}{(x-1)(x+1)}', '(2x-1)/((x-1)(x+1))'), D: [T(1, E('-2x^{2}+2x-2', '-2x^2+2x-2'), E('(x^{2}-1)^{2}', '(x^2-1)^2'))], dom: [-0.8, 0.8], wr: [[T(1, null, xE)]] },
  { f: E('\\frac{1}{x^{5}}', '1/x^5'), D: [T(-5, null, X(6))], dom: [0.4, 3], wr: [[T(-5, null, X(4))], [T(1, null, E('5x^{4}', '5x^4'))]] },
  { f: E('\\frac{x^{2}+x-3}{x+1}', '(x^2+x-3)/(x+1)'), D: [T(1, E('x^{2}+2x+4', 'x^2+2x+4'), E('(x+1)^{2}', '(x+1)^2'))], dom: [0, 3], wr: [[T(2, xE), T(1)]] },
  { f: E('\\frac{6x^{4}}{7x^{2}-x+3}', '6x^4/(7x^2-x+3)'), D: [T(1, E('84x^{5}-18x^{4}+72x^{3}', '84x^5-18x^4+72x^3'), E('(7x^{2}-x+3)^{2}', '(7x^2-x+3)^2'))], dom: [-2, 2], wr: [[T(24, X(3), E('14x-1', '14x-1'))]] },
  { f: E('\\frac{x^{2}-4x}{5x+2}', '(x^2-4x)/(5x+2)'), D: [T(1, E('5x^{2}+4x-8', '5x^2+4x-8'), E('(5x+2)^{2}', '(5x+2)^2'))], dom: [0, 3], wr: [[T(q(1, 5), E('2x-4', '2x-4'))]] },
  // Bloc 3 · exponencials (21-30)
  { f: E('e^{x}', 'exp(x)'), D: [t1('e^{x}', 'exp(x)')], wr: [[t1('xe^{x-1}', 'x*exp(x-1)')]] },
  { f: E('e^{3x-2}', 'exp(3x-2)'), D: [T(3, E('e^{3x-2}', 'exp(3x-2)'))], wr: [[t1('e^{3x-2}', 'exp(3x-2)')], [t1('(3x-2)e^{3x-3}', '(3x-2)*exp(3x-3)')]] },
  { f: E('2^{x}', '2^x'), D: [t1('2^{x}\\ln 2', '2^x*log(2)')], wr: [[t1('x\\,2^{x-1}', 'x*2^(x-1)')], [t1('2^{x}', '2^x')], [T(1, E('2^{x}', '2^x'), lnA(2))]] },
  { f: E('2^{x^{2}-3x+1}', '2^(x^2-3x+1)'), D: [t1('(2x-3)\\,2^{x^{2}-3x+1}\\ln 2', '(2x-3)*2^(x^2-3x+1)*log(2)')], dom: [-1, 3], wr: [[t1('2^{x^{2}-3x+1}\\ln 2', '2^(x^2-3x+1)*log(2)')], [t1('(2x-3)\\,2^{x^{2}-3x+1}', '(2x-3)*2^(x^2-3x+1)')]] },
  { f: E('e^{-x^{2}}+e^{x}', 'exp(-x^2)+exp(x)'), D: [T(-2, E('xe^{-x^{2}}', 'x*exp(-x^2)')), t1('e^{x}', 'exp(x)')], wr: [[t1('e^{-x^{2}}', 'exp(-x^2)'), t1('e^{x}', 'exp(x)')]] },
  { f: E('(e^{x}+1)^{2}', '(exp(x)+1)^2'), D: [T(2, E('e^{x}(e^{x}+1)', 'exp(x)*(exp(x)+1)'))], wr: [[T(2, E('(e^{x}+1)', 'exp(x)+1'))]] },
  { f: E('\\frac{e^{x}}{x^{2}+1}', 'exp(x)/(x^2+1)'), D: [T(1, E('e^{x}(x^{2}-2x+1)', 'exp(x)*(x^2-2x+1)'), E('(x^{2}+1)^{2}', '(x^2+1)^2'))], wr: [[T(1, E('e^{x}', 'exp(x)'), E('2x', '2x'))]] },
  { f: E('x^{2}e^{x}', 'x^2*exp(x)'), D: [T(2, E('xe^{x}', 'x*exp(x)')), t1('x^{2}e^{x}', 'x^2*exp(x)')], wr: [[T(2, E('xe^{x}', 'x*exp(x)'))]] },
  { f: E('e^{-3x^{2}+2}', 'exp(-3x^2+2)'), D: [T(-6, E('xe^{-3x^{2}+2}', 'x*exp(-3x^2+2)'))], wr: [[t1('e^{-3x^{2}+2}', 'exp(-3x^2+2)')], [T(-6, E('e^{-3x^{2}+2}', 'exp(-3x^2+2)'))]] },
  { f: E('e^{\\frac{1}{x}}', 'exp(1/x)'), D: [T(-1, E('e^{\\frac{1}{x}}', 'exp(1/x)'), E('x^{2}', 'x^2'))], dom: [0.4, 3], wr: [[t1('e^{\\frac{1}{x}}', 'exp(1/x)')], [T(1, E('e^{\\frac{1}{x}}', 'exp(1/x)'), xE)]] },
  // Bloc 4 · arrels (31-40)
  { f: E('\\sqrt{x}', 'sqrt(x)'), D: [T(1, null, E('2\\sqrt{x}', '2*sqrt(x)'))], dom: [0.2, 4], wr: [[T(1, null, E('\\sqrt{x}', 'sqrt(x)'))], [T(q(1, 2), E('\\sqrt{x}', 'sqrt(x)'))]] },
  { f: E('\\sqrt{2x-2}', 'sqrt(2x-2)'), D: [T(1, null, E('\\sqrt{2x-2}', 'sqrt(2x-2)'))], dom: [1.2, 4], wr: [[T(1, null, E('2\\sqrt{2x-2}', '2*sqrt(2x-2)'))]] },
  { f: E('\\sqrt{x^{2}-2e^{x}}', 'sqrt(x^2-2*exp(x))'), D: [T(1, E('x-e^{x}', 'x-exp(x)'), E('\\sqrt{x^{2}-2e^{x}}', 'sqrt(x^2-2*exp(x))'))], dom: [-3, -1.1], wr: [[T(1, null, E('2\\sqrt{x^{2}-2e^{x}}', '2*sqrt(x^2-2*exp(x))'))]] },
  { f: E('\\frac{1}{\\sqrt[3]{x}}', '1/cbrt(x)'), D: [T(q(-1, 3), null, E('\\sqrt[3]{x^{4}}', 'cbrt(x^4)'))], dom: [0.3, 3], wr: [[T(q(-1, 3), null, E('\\sqrt[3]{x^{2}}', 'cbrt(x^2)'))], [T(1, null, E('3\\sqrt[3]{x^{2}}', '3*cbrt(x^2)'))]] },
  { f: E('\\sqrt{\\frac{1}{x}}', 'sqrt(1/x)'), D: [T(q(-1, 2), null, E('\\sqrt{x^{3}}', 'sqrt(x^3)'))], dom: [0.3, 3], wr: [[T(q(1, 2), null, E('\\sqrt{x}', 'sqrt(x)'))], [T(q(-1, 2), null, E('\\sqrt{x}', 'sqrt(x)'))]] },
  { f: E('\\sqrt{3x^{2}+e^{x^{2}}}', 'sqrt(3x^2+exp(x^2))'), D: [T(1, E('3x+xe^{x^{2}}', '3x+x*exp(x^2)'), E('\\sqrt{3x^{2}+e^{x^{2}}}', 'sqrt(3x^2+exp(x^2))'))], dom: [-1.5, 1.5], wr: [[T(1, null, E('2\\sqrt{3x^{2}+e^{x^{2}}}', '2*sqrt(3x^2+exp(x^2))'))]] },
  { f: E('\\sqrt[3]{5x^{3}-1}', 'cbrt(5x^3-1)'), D: [T(5, X(2), E('\\sqrt[3]{(5x^{3}-1)^{2}}', 'cbrt((5x^3-1)^2)'))], dom: [0.8, 2], wr: [[T(1, null, E('3\\sqrt[3]{(5x^{3}-1)^{2}}', '3*cbrt((5x^3-1)^2)'))]] },
  { f: E('\\frac{e^{\\sqrt{x}}}{\\sqrt{x}}', 'exp(sqrt(x))/sqrt(x)'), D: [T(1, E('e^{\\sqrt{x}}(\\sqrt{x}-1)', 'exp(sqrt(x))*(sqrt(x)-1)'), E('2x\\sqrt{x}', '2*x*sqrt(x)'))], dom: [0.3, 4], wr: [[T(1, E('e^{\\sqrt{x}}', 'exp(sqrt(x))'), xE)]] },
  { f: E('\\sqrt{x^{3}-2x^{2}-x+1}', 'sqrt(x^3-2x^2-x+1)'), D: [T(1, E('3x^{2}-4x-1', '3x^2-4x-1'), E('2\\sqrt{x^{3}-2x^{2}-x+1}', '2*sqrt(x^3-2x^2-x+1)'))], dom: [-0.7, 0.45], wr: [[T(1, null, E('2\\sqrt{x^{3}-2x^{2}-x+1}', '2*sqrt(x^3-2x^2-x+1)'))]] },
  { f: E('\\frac{\\sqrt{x}}{x^{2}}', 'sqrt(x)/x^2'), D: [T(q(-3, 2), null, E('x^{2}\\sqrt{x}', 'x^2*sqrt(x)'))], dom: [0.3, 3], wr: [[T(1, null, E('4x\\sqrt{x}', '4*x*sqrt(x)'))]] },
  // Bloc 5 · logarítmiques (41-50)
  { f: E('\\ln(x)', 'log(x)'), D: [T(1, null, xE)], dom: [0.3, 4], wr: [[T(1, null, E('x\\ln 10', 'x*log(10)'))], [T(-1, null, X(2))]] },
  { f: E('\\log_{3}(x)', 'log(x)/log(3)'), D: [T(1, null, E('x\\ln 3', 'x*log(3)'))], dom: [0.3, 4], wr: [[T(1, null, xE)], [T(1, lnA(3), xE)]] },
  { f: E('\\ln(x^{2}+1)', 'log(x^2+1)'), D: [T(2, xE, E('x^{2}+1', 'x^2+1'))], wr: [[T(1, null, E('x^{2}+1', 'x^2+1'))]] },
  { f: E('\\log_{5}(x^{2}+1)', 'log(x^2+1)/log(5)'), D: [T(2, xE, E('(x^{2}+1)\\ln 5', '(x^2+1)*log(5)'))], wr: [[T(2, xE, E('x^{2}+1', 'x^2+1'))]] },
  { f: E('\\ln(3x^{3}-2x^{2}+5)', 'log(3x^3-2x^2+5)'), D: [T(1, E('9x^{2}-4x', '9x^2-4x'), E('3x^{3}-2x^{2}+5', '3x^3-2x^2+5'))], dom: [-0.8, 2], wr: [[T(1, null, E('3x^{3}-2x^{2}+5', '3x^3-2x^2+5'))]] },
  { f: E('\\ln(e^{x}-1)', 'log(exp(x)-1)'), D: [T(1, E('e^{x}', 'exp(x)'), E('e^{x}-1', 'exp(x)-1'))], dom: [0.3, 3], wr: [[T(1, null, E('e^{x}-1', 'exp(x)-1'))]] },
  { f: E('\\ln\\left(\\sqrt{x^{2}-1}\\right)', 'log(sqrt(x^2-1))'), D: [T(1, xE, E('x^{2}-1', 'x^2-1'))], dom: [1.3, 4], wr: [[T(1, null, E('\\sqrt{x^{2}-1}', 'sqrt(x^2-1)'))], [T(2, xE, E('x^{2}-1', 'x^2-1'))]] },
  { f: E('\\ln^{2}(5x-1)', 'log(5x-1)^2'), D: [T(10, E('\\ln(5x-1)', 'log(5x-1)'), E('5x-1', '5x-1'))], dom: [0.4, 3], wr: [[T(2, E('\\ln(5x-1)', 'log(5x-1)'))], [T(2, E('\\ln(5x-1)', 'log(5x-1)'), E('5x-1', '5x-1'))]] },
  { f: E('e^{x}\\cdot\\ln(2x)', 'exp(x)*log(2x)'), D: [t1('e^{x}\\ln(2x)', 'exp(x)*log(2x)'), T(1, E('e^{x}', 'exp(x)'), xE)], dom: [0.3, 3], wr: [[T(1, E('e^{x}', 'exp(x)'), xE)]] },
  { f: E('\\ln(\\ln(x^{2}-3x))', 'log(log(x^2-3x))'), D: [T(1, E('2x-3', '2x-3'), E('(x^{2}-3x)\\ln(x^{2}-3x)', '(x^2-3x)*log(x^2-3x)'))], dom: [3.5, 6], wr: [[T(1, null, E('\\ln(x^{2}-3x)', 'log(x^2-3x)'))]] },
  // Bloc 6 · trigonomètriques (51-60)
  { f: E('\\sin(x)', 'sin(x)'), D: [t1('\\cos(x)', 'cos(x)')], wr: [[T(-1, E('\\cos(x)', 'cos(x)'))], [T(-1, E('\\sin(x)', 'sin(x)'))]] },
  { f: E('\\cos(x)', 'cos(x)'), D: [T(-1, E('\\sin(x)', 'sin(x)'))], wr: [[t1('\\sin(x)', 'sin(x)')], [T(-1, E('\\cos(x)', 'cos(x)'))]] },
  { f: E('\\tan(x)', 'tan(x)'), D: [T(1, null, E('\\cos^{2}(x)', 'cos(x)^2'))], dom: [-1.2, 1.2], wr: [[T(-1, null, E('\\cos^{2}(x)', 'cos(x)^2'))], [T(1, null, E('\\sin^{2}(x)', 'sin(x)^2'))]] },
  { f: E('\\sin(3x^{2}-5x-7)', 'sin(3x^2-5x-7)'), D: [t1('(6x-5)\\cos(3x^{2}-5x-7)', '(6x-5)*cos(3x^2-5x-7)')], wr: [[t1('\\cos(3x^{2}-5x-7)', 'cos(3x^2-5x-7)')], [T(-1, E('(6x-5)\\cos(3x^{2}-5x-7)', '(6x-5)*cos(3x^2-5x-7)'))]] },
  { f: E('\\cos(x^{2}+e^{x^{2}})', 'cos(x^2+exp(x^2))'), D: [T(-1, E('(2x+2xe^{x^{2}})\\sin(x^{2}+e^{x^{2}})', '(2x+2x*exp(x^2))*sin(x^2+exp(x^2))'))], dom: [-1.2, 1.2], wr: [[T(-1, E('\\sin(x^{2}+e^{x^{2}})', 'sin(x^2+exp(x^2))'))], [T(-1, E('(2x+e^{x^{2}})\\sin(x^{2}+e^{x^{2}})', '(2x+exp(x^2))*sin(x^2+exp(x^2))'))]] },
  { f: E('\\tan(2x^{2}-3x+7)', 'tan(2x^2-3x+7)'), D: [T(1, E('4x-3', '4x-3'), E('\\cos^{2}(2x^{2}-3x+7)', 'cos(2x^2-3x+7)^2'))], dom: [0.3, 1.2], wr: [[T(1, null, E('\\cos^{2}(2x^{2}-3x+7)', 'cos(2x^2-3x+7)^2'))]] },
  { f: E('\\cos(\\ln(3x^{2}-1))', 'cos(log(3x^2-1))'), D: [T(-6, E('x\\sin(\\ln(3x^{2}-1))', 'x*sin(log(3x^2-1))'), E('3x^{2}-1', '3x^2-1'))], dom: [0.7, 3], wr: [[T(-1, E('\\sin(\\ln(3x^{2}-1))', 'sin(log(3x^2-1))'), E('3x^{2}-1', '3x^2-1'))]] },
  { f: E('\\sin\\left(\\sqrt{\\ln(x)}\\right)', 'sin(sqrt(log(x)))'), D: [T(1, E('\\cos\\left(\\sqrt{\\ln(x)}\\right)', 'cos(sqrt(log(x)))'), E('2x\\sqrt{\\ln(x)}', '2*x*sqrt(log(x))'))], dom: [1.3, 5], wr: [[T(1, E('\\cos\\left(\\sqrt{\\ln(x)}\\right)', 'cos(sqrt(log(x)))'), E('2\\sqrt{\\ln(x)}', '2*sqrt(log(x))'))]] },
  { f: E('\\sin^{7}(x)', 'sin(x)^7'), D: [T(7, E('\\sin^{6}(x)\\cos(x)', 'sin(x)^6*cos(x)'))], wr: [[T(7, E('\\sin^{6}(x)', 'sin(x)^6'))], [T(7, E('\\cos^{6}(x)', 'cos(x)^6'))]] },
  { f: E('\\tan(e^{-x^{2}-1})', 'tan(exp(-x^2-1))'), D: [T(-2, E('xe^{-x^{2}-1}', 'x*exp(-x^2-1)'), E('\\cos^{2}(e^{-x^{2}-1})', 'cos(exp(-x^2-1))^2'))], wr: [[T(1, E('e^{-x^{2}-1}', 'exp(-x^2-1)'), E('\\cos^{2}(e^{-x^{2}-1})', 'cos(exp(-x^2-1))^2'))]] },
  // Bloc 7 · arc-trigonomètriques (61-70)
  { f: E('\\arcsin(x)', 'asin(x)'), D: [T(1, null, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], dom: [-0.9, 0.9], wr: [[T(-1, null, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], [T(1, null, E('1+x^{2}', '1+x^2'))]] },
  { f: E('\\arccos(x)', 'acos(x)'), D: [T(-1, null, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], dom: [-0.9, 0.9], wr: [[T(1, null, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], [T(-1, null, E('1+x^{2}', '1+x^2'))]] },
  { f: E('\\arctan(x)', 'atan(x)'), D: [T(1, null, E('1+x^{2}', '1+x^2'))], wr: [[T(1, null, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], [T(-1, null, E('1+x^{2}', '1+x^2'))]] },
  { f: E('\\arcsin(2x-1)', 'asin(2x-1)'), D: [T(2, null, E('\\sqrt{1-(2x-1)^{2}}', 'sqrt(1-(2x-1)^2)'))], dom: [0.1, 0.9], wr: [[T(1, null, E('\\sqrt{1-(2x-1)^{2}}', 'sqrt(1-(2x-1)^2)'))]] },
  { f: E('\\arccos(x^{3}-x^{2})', 'acos(x^3-x^2)'), D: [T(-1, E('3x^{2}-2x', '3x^2-2x'), E('\\sqrt{1-(x^{3}-x^{2})^{2}}', 'sqrt(1-(x^3-x^2)^2)'))], dom: [-0.6, 1.4], wr: [[T(-1, null, E('\\sqrt{1-(x^{3}-x^{2})^{2}}', 'sqrt(1-(x^3-x^2)^2)'))], [T(1, E('3x^{2}-2x', '3x^2-2x'), E('\\sqrt{1-(x^{3}-x^{2})^{2}}', 'sqrt(1-(x^3-x^2)^2)'))]] },
  { f: E('\\arctan(e^{x})', 'atan(exp(x))'), D: [T(1, E('e^{x}', 'exp(x)'), E('1+e^{2x}', '1+exp(2x)'))], wr: [[T(1, null, E('1+e^{2x}', '1+exp(2x)'))]] },
  { f: E('\\arcsin^{3}(x)', 'asin(x)^3'), D: [T(3, E('\\arcsin^{2}(x)', 'asin(x)^2'), E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], dom: [-0.9, 0.9], wr: [[T(3, E('\\arcsin^{2}(x)', 'asin(x)^2'))]] },
  { f: E('\\arctan\\left(\\sqrt{x}\\right)', 'atan(sqrt(x))'), D: [T(1, null, E('2\\sqrt{x}(1+x)', '2*sqrt(x)*(1+x)'))], dom: [0.2, 4], wr: [[T(1, null, E('1+x', '1+x'))]] },
  { f: E('\\arccos(\\ln(x+1))', 'acos(log(x+1))'), D: [T(-1, null, E('(x+1)\\sqrt{1-\\ln^{2}(x+1)}', '(x+1)*sqrt(1-log(x+1)^2)'))], dom: [-0.5, 1.5], wr: [[T(-1, null, E('\\sqrt{1-\\ln^{2}(x+1)}', 'sqrt(1-log(x+1)^2)'))]] },
  { f: E('\\arcsin(-x^{2}-1)', 'asin(-x^2-1)'), D: [T(-2, xE, E('\\sqrt{1-(-x^{2}-1)^{2}}', 'sqrt(1-(-x^2-1)^2)'))], dom: [0.3, 1.5], cplx: true,
    note: 'Compte: $-x^2-1\\le -1$, així que $\\arcsin(-x^2-1)$ només existeix a $x=0$ i la funció no és derivable en cap interval. Aquí es demana la derivada <b>formal</b> amb la regla de la cadena.',
    wr: [[T(-2, xE, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))], [T(1, null, E('\\sqrt{1-(-x^{2}-1)^{2}}', 'sqrt(1-(-x^2-1)^2)'))]] },
  // Bloc 8 · compostes (71-80)
  { f: E('(3x^{4}-2x+1)^{5}', '(3x^4-2x+1)^5'), D: [T(5, E('(3x^{4}-2x+1)^{4}(12x^{3}-2)', '(3x^4-2x+1)^4*(12x^3-2)'))], dom: [-1.2, 1.2], wr: [[T(5, E('(3x^{4}-2x+1)^{4}', '(3x^4-2x+1)^4'))]] },
  { f: E('\\ln(\\tan(x))', 'log(tan(x))'), D: [T(1, null, E('\\sin(x)\\cos(x)', 'sin(x)*cos(x)'))], dom: [0.2, 1.4], wr: [[T(1, null, E('\\tan(x)', 'tan(x)'))], [T(1, null, E('\\cos^{2}(x)', 'cos(x)^2'))]] },
  { f: E('\\ln^{4}(x^{2}-1)', 'log(x^2-1)^4'), D: [T(8, E('x\\ln^{3}(x^{2}-1)', 'x*log(x^2-1)^3'), E('x^{2}-1', 'x^2-1'))], dom: [1.3, 4], wr: [[T(4, E('\\ln^{3}(x^{2}-1)', 'log(x^2-1)^3'))], [T(4, E('\\ln^{3}(x^{2}-1)', 'log(x^2-1)^3'), E('x^{2}-1', 'x^2-1'))]] },
  { f: E('\\tan^{2}(x^{3}-8)', 'tan(x^3-8)^2'), D: [T(6, E('x^{2}\\tan(x^{3}-8)', 'x^2*tan(x^3-8)'), E('\\cos^{2}(x^{3}-8)', 'cos(x^3-8)^2'))], dom: [1.9, 2.08], wr: [[T(2, E('\\tan(x^{3}-8)', 'tan(x^3-8)'), E('\\cos^{2}(x^{3}-8)', 'cos(x^3-8)^2'))]] },
  { f: E('\\left(\\frac{x^{2}}{x-1}\\right)^{3}', '(x^2/(x-1))^3'), D: [T(3, E('x^{4}(x^{2}-2x)', 'x^4*(x^2-2x)'), E('(x-1)^{4}', '(x-1)^4'))], dom: [1.3, 4], wr: [[T(3, X(4), E('(x-1)^{2}', '(x-1)^2'))]] },
  { f: E('e^{\\sin(2x)}', 'exp(sin(2x))'), D: [T(2, E('\\cos(2x)\\,e^{\\sin(2x)}', 'cos(2x)*exp(sin(2x))'))], wr: [[t1('\\cos(2x)\\,e^{\\sin(2x)}', 'cos(2x)*exp(sin(2x))')], [t1('e^{\\sin(2x)}', 'exp(sin(2x))')]] },
  { f: E('\\sqrt{\\cos(x)}', 'sqrt(cos(x))'), D: [T(-1, E('\\sin(x)', 'sin(x)'), E('2\\sqrt{\\cos(x)}', '2*sqrt(cos(x))'))], dom: [-1.3, 1.3], wr: [[T(1, null, E('2\\sqrt{\\cos(x)}', '2*sqrt(cos(x))'))], [T(1, E('\\sin(x)', 'sin(x)'), E('2\\sqrt{\\cos(x)}', '2*sqrt(cos(x))'))]] },
  { f: E('\\cos(\\sin(x))', 'cos(sin(x))'), D: [T(-1, E('\\cos(x)\\sin(\\sin(x))', 'cos(x)*sin(sin(x))'))], wr: [[T(-1, E('\\sin(\\sin(x))', 'sin(sin(x))'))], [T(-1, E('\\sin(\\cos(x))', 'sin(cos(x))'))]] },
  { f: E('\\sin(\\cos(x))', 'sin(cos(x))'), D: [T(-1, E('\\sin(x)\\cos(\\cos(x))', 'sin(x)*cos(cos(x))'))], wr: [[t1('\\cos(\\cos(x))', 'cos(cos(x))')], [t1('\\sin(x)\\cos(\\cos(x))', 'sin(x)*cos(cos(x))')]] },
  { f: E('\\sin^{2}(x^{2})', 'sin(x^2)^2'), D: [T(4, E('x\\sin(x^{2})\\cos(x^{2})', 'x*sin(x^2)*cos(x^2)'))], wr: [[T(2, E('\\sin(x^{2})\\cos(x^{2})', 'sin(x^2)*cos(x^2)'))], [T(2, E('\\sin(x^{2})', 'sin(x^2)'))]] },
  // Bloc 9 · compostes (81-90)
  { f: E('\\sin\\left(\\sqrt{x^{2}+3x}\\right)', 'sin(sqrt(x^2+3x))'), D: [T(1, E('(2x+3)\\cos\\left(\\sqrt{x^{2}+3x}\\right)', '(2x+3)*cos(sqrt(x^2+3x))'), E('2\\sqrt{x^{2}+3x}', '2*sqrt(x^2+3x)'))], dom: [0.2, 3], wr: [[t1('\\cos\\left(\\sqrt{x^{2}+3x}\\right)', 'cos(sqrt(x^2+3x))')], [T(1, E('\\cos\\left(\\sqrt{x^{2}+3x}\\right)', 'cos(sqrt(x^2+3x))'), E('2\\sqrt{x^{2}+3x}', '2*sqrt(x^2+3x)'))]] },
  { f: E('\\cos\\left(\\frac{x-1}{x}\\right)', 'cos((x-1)/x)'), D: [T(-1, E('\\sin\\left(\\frac{x-1}{x}\\right)', 'sin((x-1)/x)'), E('x^{2}', 'x^2'))], dom: [0.4, 3], wr: [[T(-1, E('\\sin\\left(\\frac{x-1}{x}\\right)', 'sin((x-1)/x)'))], [T(1, E('\\sin\\left(\\frac{x-1}{x}\\right)', 'sin((x-1)/x)'), E('x^{2}', 'x^2'))]] },
  { f: E('\\ln^{5}(\\sin(x^{2}))', 'log(sin(x^2))^5'), D: [T(10, E('x\\ln^{4}(\\sin(x^{2}))\\cos(x^{2})', 'x*log(sin(x^2))^4*cos(x^2)'), E('\\sin(x^{2})', 'sin(x^2)'))], dom: [0.3, 1.7], wr: [[T(5, E('\\ln^{4}(\\sin(x^{2}))', 'log(sin(x^2))^4'), E('\\sin(x^{2})', 'sin(x^2)'))]] },
  { f: E('e^{-x^{2}-x^{3}-\\ln(x)}', 'exp(-x^2-x^3-log(x))'), D: [T(-1, E('\\left(2x+3x^{2}+\\frac{1}{x}\\right)e^{-x^{2}-x^{3}-\\ln(x)}', '(2x+3x^2+1/x)*exp(-x^2-x^3-log(x))'))], dom: [0.3, 1.5], wr: [[t1('e^{-x^{2}-x^{3}-\\ln(x)}', 'exp(-x^2-x^3-log(x))')], [T(-1, E('\\left(2x+3x^{2}\\right)e^{-x^{2}-x^{3}-\\ln(x)}', '(2x+3x^2)*exp(-x^2-x^3-log(x))'))]] },
  { f: E('(\\sin(x)-\\cos(x))^{5}', '(sin(x)-cos(x))^5'), D: [T(5, E('(\\sin(x)-\\cos(x))^{4}(\\cos(x)+\\sin(x))', '(sin(x)-cos(x))^4*(cos(x)+sin(x))'))], wr: [[T(5, E('(\\sin(x)-\\cos(x))^{4}(\\cos(x)-\\sin(x))', '(sin(x)-cos(x))^4*(cos(x)-sin(x))'))], [T(5, E('(\\sin(x)-\\cos(x))^{4}', '(sin(x)-cos(x))^4'))]] },
  { f: E('\\frac{x}{\\ln(x)}', 'x/log(x)'), D: [T(1, E('\\ln(x)-1', 'log(x)-1'), E('\\ln^{2}(x)', 'log(x)^2'))], dom: [1.3, 4], wr: [[t1('x', 'x')], [T(1, E('1-\\ln(x)', '1-log(x)'), E('\\ln^{2}(x)', 'log(x)^2'))]] },
  { f: E('(1-2e^{3x})^{6}', '(1-2*exp(3x))^6'), D: [T(-36, E('e^{3x}(1-2e^{3x})^{5}', 'exp(3x)*(1-2*exp(3x))^5'))], dom: [-1.5, 0.5], wr: [[T(6, E('(1-2e^{3x})^{5}', '(1-2*exp(3x))^5'))], [T(-12, E('e^{3x}(1-2e^{3x})^{5}', 'exp(3x)*(1-2*exp(3x))^5'))]] },
  { f: E('\\left(\\sqrt[3]{x^{2}-1}\\right)^{5}', 'cbrt(x^2-1)^5'), D: [T(q(10, 3), E('x\\sqrt[3]{(x^{2}-1)^{2}}', 'x*cbrt((x^2-1)^2)'))], dom: [1.1, 3], wr: [[T(q(5, 3), E('\\sqrt[3]{(x^{2}-1)^{2}}', 'cbrt((x^2-1)^2)'))]] },
  { f: E('(x+1)\\ln(x+1)', '(x+1)*log(x+1)'), D: [t1('\\ln(x+1)', 'log(x+1)'), T(1)], dom: [-0.5, 3], wr: [[T(1, null, E('x+1', 'x+1'))], [t1('\\ln(x+1)', 'log(x+1)')]] },
  { f: E('(2x+1)^{3}3^{x}', '(2x+1)^3*3^x'), D: [T(6, E('(2x+1)^{2}3^{x}', '(2x+1)^2*3^x')), t1('(2x+1)^{3}3^{x}\\ln 3', '(2x+1)^3*3^x*log(3)')], wr: [[T(6, E('(2x+1)^{2}3^{x}\\ln 3', '(2x+1)^2*3^x*log(3)'))], [T(3, E('(2x+1)^{2}3^{x}', '(2x+1)^2*3^x')), t1('(2x+1)^{3}3^{x}\\ln 3', '(2x+1)^3*3^x*log(3)')]] },
  // Bloc 10 · compostes (91-100)
  { f: E('3\\sin(x^{2})+3\\sin^{2}(x)', '3sin(x^2)+3sin(x)^2'), D: [T(6, E('x\\cos(x^{2})', 'x*cos(x^2)')), T(6, E('\\sin(x)\\cos(x)', 'sin(x)*cos(x)'))], wr: [[T(3, E('\\cos(x^{2})', 'cos(x^2)')), T(6, E('\\sin(x)', 'sin(x)'))], [T(6, E('x\\cos(x^{2})', 'x*cos(x^2)')), T(6, E('\\sin(x)', 'sin(x)'))]] },
  { f: E('10x^{4}-3x+\\ln(x^{2})', '10x^4-3x+log(x^2)'), D: [T(40, X(3)), T(-3), T(2, null, xE)], dom: [0.3, 3], wr: [[T(40, X(3)), T(-3), T(1, null, X(2))]] },
  { f: E('e^{(\\sqrt{x}+1)^{2}}', 'exp((sqrt(x)+1)^2)'), D: [T(1, E('(\\sqrt{x}+1)e^{(\\sqrt{x}+1)^{2}}', '(sqrt(x)+1)*exp((sqrt(x)+1)^2)'), E('\\sqrt{x}', 'sqrt(x)'))], dom: [0.2, 2], wr: [[T(2, E('(\\sqrt{x}+1)e^{(\\sqrt{x}+1)^{2}}', '(sqrt(x)+1)*exp((sqrt(x)+1)^2)'))]] },
  { f: E('\\sqrt[3]{\\ln(x^{2}-1)}', 'cbrt(log(x^2-1))'), D: [T(2, xE, E('3(x^{2}-1)\\sqrt[3]{\\ln^{2}(x^{2}-1)}', '3*(x^2-1)*cbrt(log(x^2-1)^2)'))], dom: [1.6, 4], wr: [[T(1, null, E('3\\sqrt[3]{\\ln^{2}(x^{2}-1)}', '3*cbrt(log(x^2-1)^2)'))]] },
  { f: E('\\ln(\\sin^{2}(x))', 'log(sin(x)^2)'), D: [T(2, E('\\cos(x)', 'cos(x)'), E('\\sin(x)', 'sin(x)'))], dom: [0.3, 2.8], wr: [[T(1, null, E('\\sin^{2}(x)', 'sin(x)^2'))], [T(1, E('\\cos(x)', 'cos(x)'), E('\\sin(x)', 'sin(x)'))]] },
  { f: E('(4x^{2}+5x-2)^{3}', '(4x^2+5x-2)^3'), D: [T(3, E('(4x^{2}+5x-2)^{2}(8x+5)', '(4x^2+5x-2)^2*(8x+5)'))], dom: [-1.5, 1], wr: [[T(3, E('(4x^{2}+5x-2)^{2}', '(4x^2+5x-2)^2'))]] },
  { f: E('\\sqrt[4]{\\ln(x)}', 'log(x)^(1/4)'), D: [T(1, null, E('4x\\sqrt[4]{\\ln^{3}(x)}', '4*x*log(x)^(3/4)'))], dom: [1.3, 5], wr: [[T(1, null, E('4\\sqrt[4]{\\ln^{3}(x)}', '4*log(x)^(3/4)'))]] },
  { f: E('2^{3x^{2}-x+10}', '2^(3x^2-x+10)'), D: [t1('(6x-1)\\,2^{3x^{2}-x+10}\\ln 2', '(6x-1)*2^(3x^2-x+10)*log(2)')], dom: [-1.5, 1.5], wr: [[t1('(6x-1)\\,2^{3x^{2}-x+10}', '(6x-1)*2^(3x^2-x+10)')], [t1('2^{3x^{2}-x+10}\\ln 2', '2^(3x^2-x+10)*log(2)')]] },
  { f: E('\\ln\\left(\\sqrt{x}+e^{3x}\\right)', 'log(sqrt(x)+exp(3x))'), D: [T(1, E('\\frac{1}{2\\sqrt{x}}+3e^{3x}', '1/(2*sqrt(x))+3*exp(3x)'), E('\\sqrt{x}+e^{3x}', 'sqrt(x)+exp(3x)'))], dom: [0.2, 2], wr: [[T(1, null, E('\\sqrt{x}+e^{3x}', 'sqrt(x)+exp(3x)'))]] },
  { f: E('x^{x}', 'x^x'), D: [t1('x^{x}(\\ln(x)+1)', 'x^x*(log(x)+1)')], dom: [0.3, 3], wr: [[t1('x\\cdot x^{x-1}', 'x*x^(x-1)')], [t1('x^{x}\\ln(x)', 'x^x*log(x)')]] },
];
PDF.forEach((p, i) => { p.n = i + 1; p.bloc = Math.floor(i / 10) + 1; p.id = 'pdf-' + (i + 1); p.d = p.bloc <= 3 ? 1 : p.bloc <= 7 ? 2 : 3; });

/* =========================================================================
   GENERADORS. Cada un: (R, d) => {f, D (termes), dom?, chk?, h (pista), wr?}
   dom absent → es busca automàticament un interval on f i f' existeixen.
   ========================================================================= */
const G = {};
const add = (bloc, d, name, fnc) => { (G[bloc] = G[bloc] || []).push({ d, name, g: fnc }); };
const linX = a => pTE(lin(1, -a)); // x - a

/* ===== BLOC 1. Polinòmiques ===== */
add(1, 1, 'poly', (R, d) => {
  const deg = d === 1 ? R.i(2, 3) : d === 2 ? R.i(3, 5) : R.i(4, 8);
  const p = randPoly(R, deg, R.nz(-9, 9), { max: 9, minTerms: d === 1 ? 2 : 3 });
  const der = pDer(p);
  const wr = [pTerms(P(p.slice(1)))];
  if (!p[0].z) wr.push(pTerms(pAdd(der, P([p[0]]))));
  return { f: pTE(p), D: pTerms(der), dom: [-2, 2], h: '(x^n)\'=n\\,x^{n-1},\\quad (k)\'=0', wr };
});
add(1, 1, 'producte', (R, d) => {
  const a = R.i(1, 4), b = R.i(1, 5), c = R.nz(-7, 7), k = d === 1 ? 1 : R.nz(-4, 4);
  const xa = a === 1 ? 'x' : `x^{${a}}`;
  const f = E(`${k === 1 ? '' : k === -1 ? '-' : k}${xa}(x^{${b}}${c > 0 ? '+' : ''}${c})`, `${k}*x^${a}*(x^${b}+(${c}))`);
  const p = pScale(pAdd(P([...Array(a + b).fill(0), 1]), P([...Array(a).fill(0), c])), k);
  return { f, D: pTerms(pDer(p)), dom: [-2, 2], h: '\\text{Primer multiplica (propietat distributiva) i després deriva cada terme.}', wr: [[XT(k * a * b, a + b - 2)]] };
});
add(1, 2, 'k(ax+b)^n', (R, d) => {
  const a = R.i(2, 6), b = R.nz(-7, 7), n = R.i(2, d === 2 ? 6 : 12), k = d === 2 ? R.pick([1, 1, -1, 2, 3]) : R.nz(-5, 5);
  const it = pTE(lin(a, b));
  return { f: S([T(k, powE(it, n))]), D: [T(k * n * a, powE(it, n - 1))], dom: [-1.5, 1.5], h: `\\left([f]^n\\right)'=n[f]^{n-1}f',\\quad (${it.t})'=${a}`, wr: [[T(k * n, powE(it, n - 1))], [T(k * a, powE(it, n - 1))]] };
});
add(1, 2, 'k(poly)^n', (R, d) => {
  const deg = d === 2 ? 2 : R.i(2, 4);
  const p = randPoly(R, deg, R.nz(-4, 5), { max: 6 }), it = pTE(p), der = pDer(p);
  const n = R.i(2, d === 2 ? 5 : 8), k = d === 2 ? 1 : R.nz(-4, 4);
  return { f: S([T(k, powE(it, n))]), D: [factorT(der, powE(it, n - 1), k * n)], dom: [-1.3, 1.3], h: `f(x)=${it.t},\\; f'(x)=${pT(der)}`, wr: [[T(k * n, powE(it, n - 1))]] };
});
add(1, 3, 'suma de potències', (R) => {
  const a = R.i(2, 5), b = R.nz(-5, 5), n = R.i(3, 12), it1 = pTE(lin(a, b));
  const p = randPoly(R, 2, R.nz(-4, 5), { max: 5 }), it2 = pTE(p), m = R.i(2, 5);
  return { f: E(`${powE(it1, n).t}+${powE(it2, m).t}`, `${powE(it1, n).e}+${powE(it2, m).e}`), D: [T(n * a, powE(it1, n - 1)), factorT(pDer(p), powE(it2, m - 1), m)], dom: [-1.2, 1.2], h: '\\text{Deriva cada sumand amb la regla de la cadena.}', wr: [[T(n, powE(it1, n - 1)), T(m, powE(it2, m - 1))]] };
});

/* ===== BLOC 2. Racionals ===== */
add(2, 1, 'k/x^n', (R, d) => {
  const n = R.i(1, d === 1 ? 4 : 7), k = R.nz(-9, 9);
  const map = { [-n]: k };
  if (d >= 2) map[R.i(1, 4)] = R.nz(-6, 6);
  if (d >= 3) map[-R.i(1, 3) - (n === 1 ? 1 : 0)] = R.nz(-5, 5);
  const ks = Object.keys(map).map(Number).sort((a, b) => b - a);
  return { f: S(ks.map(p => XT(map[p], p))), D: ks.map(p => XT(map[p] * p, p - 1)), dom: [0.4, 3], h: '\\frac{k}{x^n}=k\\,x^{-n}\\;\\Rightarrow\\;(k\\,x^{-n})\'=-n\\,k\\,x^{-n-1}', wr: [ks.map(p => XT(map[p] * p, p + 1))] };
});
add(2, 1, 'lin/lin', (R, d) => {
  let a, b, c, e; do { a = R.nz(-5, 5); b = R.i(-6, 6); c = d === 1 ? 1 : R.nz(-4, 4); e = R.nz(-6, 6); } while (a * e - b * c === 0);
  const N = lin(a, b), Dn = lin(c, e), dt = pTE(Dn), r = -e / c;
  return { f: fracTE(pTE(N), dt), D: [T(a * e - b * c, null, powE(dt, 2))], dom: [r + 0.3, r + 2.5], chk: dt.e, h: '\\left(\\frac{f}{g}\\right)\'=\\frac{f\'g-fg\'}{g^2}', wr: [[T(b * c - a * e, null, powE(dt, 2))], [T(q(a, c))]] };
});
add(2, 2, 'quocient', (R, d) => {
  for (let t = 0; t < 20; t++) {
    const N = randPoly(R, d === 2 ? R.i(1, 2) : 2, R.nz(-5, 5), { minTerms: 1 }), Dn = randPoly(R, d === 2 ? 1 : 2, d === 2 ? R.nz(-4, 4) : R.i(1, 3), { minTerms: 2 });
    const num = pAdd(pMul(pDer(N), Dn), pScale(pMul(N, pDer(Dn)), -1));
    if (isZero(num)) continue;
    const dt = pTE(Dn);
    const wnum = pScale(num, -1);
    return { f: fracTE(pTE(N), dt), D: [factorT(num, null, 1, powE(dt, 2))], chk: dt.e, h: `\\frac{f'g-fg'}{g^2},\\quad f'=${pT(pDer(N))},\\; g'=${pT(pDer(Dn))}`, wr: [[factorT(wnum, null, 1, powE(dt, 2))], [factorT(pDer(N), null, 1, pTE(pDer(Dn)))]] };
  }
  return null;
});
add(2, 3, 'poly/x^k', (R) => {
  const k = R.i(1, 3), p = randPoly(R, R.i(k, k + 2), R.nz(1, 6), { max: 8, minTerms: 2 });
  const map = {}; p.forEach((c, i) => { if (!c.z) map[i - k] = c; });
  const ks = Object.keys(map).map(Number).sort((a, b) => b - a);
  return { f: fracTE(pTE(p), X(k)), D: ks.map(pp => XT(q(map[pp]).mul(pp), pp - 1)), dom: [0.4, 3], h: `\\text{Divideix cada terme per } x^{${k}} \\text{ i deriva les potències.}` };
});

/* ===== BLOC 3. Exponencials ===== */
add(3, 1, 'e^(ax+b)', (R, d) => {
  const a = R.nz(-5, 6), b = d === 1 ? 0 : R.nz(-4, 4), m = d === 1 ? R.i(1, 3) : R.nz(-7, 7);
  const ar = pTE(lin(a, b));
  return { f: S([T(m, ex(ar))]), D: [T(m * a, ex(ar))], dom: [-1, 1], h: `(e^{f})'=f'e^{f},\\quad (${ar.t})'=${a}`, wr: [[T(m, ex(ar))]] };
});
add(3, 1, 'a^(bx+c)', (R, d) => {
  const a = R.pick([2, 3, 5, 7, 10]), b = d === 1 ? 1 : R.nz(-4, 4), c = d === 3 ? R.nz(-3, 3) : 0, m = d === 1 ? 1 : R.nz(-5, 5);
  const ar = pTE(lin(b, c)), pw = E(`${a}^{${ar.t}}`, `${a}^${ar.e}`);
  return { f: S([T(m, pw)]), D: [T(m * b, mulE(pw, lnA(a)))], dom: [-1.5, 1.5], h: '(a^{f})\'=f\'\\,a^{f}\\ln a', wr: [[T(m * b, pw)], [T(m * b, pw, lnA(a))]] };
});
add(3, 2, 'e^poly', (R, d) => {
  const p = randPoly(R, d === 2 ? 2 : R.i(2, 3), R.nz(-3, 3), { max: 4 }), it = pTE(p), der = pDer(p);
  return { f: ex(it), D: [factorT(der, ex(it))], dom: [-1, 1], h: `(e^{f})'=f'e^{f},\\quad f'=${pT(der)}`, wr: [[T(1, ex(it))]] };
});
add(3, 2, 'x^n e^ax', (R, d) => {
  const n = R.i(1, d === 2 ? 3 : 5), a = R.nz(-3, 3), ea = ex(kx(a));
  return { f: mulE(X(n), ea), D: [XT(n, n - 1, ea), XT(a, n, ea)], dom: [-1.2, 1.2], h: '(f\\,g)\'=f\'g+fg\'', wr: [[XT(n * a, n - 1, ea)]] };
});
add(3, 3, 'e^x/(x^2+c)', (R) => {
  const a = R.nz(-3, 3), c = R.i(1, 5), ea = ex(kx(a)), den = pTE(P([c, 0, 1]));
  const num = P([a * c, -2, a]);
  return { f: fracTE(ea, den), D: [factorT(num, ea, 1, powE(den, 2))], dom: [-1.5, 1.5], h: '\\left(\\frac{f}{g}\\right)\'=\\frac{f\'g-fg\'}{g^2}', wr: [[T(q(a, 2), ea, xE)]] };
});
add(3, 3, '(e^ax+c)^n', (R) => {
  const a = R.nz(-3, 3), c = R.nz(-4, 4), n = R.i(2, 6), ea = ex(kx(a));
  const base = E(`${ea.t}${c > 0 ? '+' : ''}${c}`, `${ea.e}+(${c})`);
  return { f: powE(base, n), D: [T(n * a, mulE(ea, powE(base, n - 1)))], dom: [-1, 1], h: `\\left([f]^n\\right)'=n[f]^{n-1}f',\\quad f'=${a === 1 ? '' : a === -1 ? '-' : a}${ea.t}`, wr: [[T(n, powE(base, n - 1))]] };
});

/* ===== BLOC 4. Arrels ===== */
add(4, 1, 'arrel de x', (R, d) => {
  let n, m; do { n = R.i(2, d === 1 ? 3 : 5); m = R.i(1, 7); } while (gcd(m, n) !== 1);
  const rootT = (n === 2 ? '\\sqrt{' : `\\sqrt[${n}]{`) + (m === 1 ? 'x' : `x^{${m}}`) + '}';
  const k = d === 1 ? 1 : R.nz(-6, 6), inv = d >= 2 && R.f() < 0.5;
  const p = inv ? q(-m, n) : q(m, n);
  const f = inv ? S([T(k, null, E(rootT, `x^(${m}/${n})`))]) : S([T(k, E(rootT, `x^(${m}/${n})`))]);
  return { f, D: [XT(p.mul(k), p.sub(1))], dom: [0.2, 3], h: `\\sqrt[n]{x^m}=x^{m/n}. \\text{ Aquí } ${inv ? '\\frac{1}{' + rootT + '}' : rootT}=x^{${p.d === 1 ? p.n : `\\frac{${p.n}}{${p.d}}`}}`, wr: [[XT(p.mul(k), p.add(1))], [XT(k, p.sub(1))]] };
});
add(4, 1, 'sqrt(poly)', (R, d) => {
  const p = d === 1 ? lin(R.i(1, 6), R.nz(-6, 6)) : randPoly(R, 2, R.i(1, 4), { max: 6 });
  const it = pTE(p), der = pDer(p), sq = sqrtE(it);
  const even = der.every(c => c.n % 2 === 0);
  const D = even ? [factorT(pScale(der, q(1, 2)), null, 1, sq)] : [factorT(der, null, q(1, 2), sq)];
  return { f: sq, D, h: `\\left(\\sqrt{f}\\right)'=\\frac{f'}{2\\sqrt{f}},\\quad f'=${pT(der)}`, wr: [[T(q(1, 2), null, sq)], [factorT(der, null, 1, sq)]] };
});
add(4, 2, 'k/sqrt(ax+b)', (R) => {
  const a = R.nz(-5, 5), b = R.nz(-6, 6), k = R.nz(-6, 6), it = pTE(lin(a, b));
  return { f: S([T(k, null, sqrtE(it))]), D: [T(q(-k * a, 2), null, E(`\\sqrt{${powE(it, 3).t}}`, `(${it.e})^(3/2)`))], h: `\\frac{${k}}{\\sqrt{${it.t}}}=${k}\\,(${it.t})^{-1/2}`, wr: [[T(q(k * a, 2), null, E(`\\sqrt{${powE(it, 3).t}}`, `(${it.e})^(3/2)`))], [T(q(-k, 2), null, E(`\\sqrt{${powE(it, 3).t}}`, `(${it.e})^(3/2)`))]] };
});
add(4, 3, 'cbrt(poly)', (R) => {
  const p = randPoly(R, R.i(1, 3), R.i(1, 4), { max: 5 }), it = pTE(p), der = pDer(p);
  const den = E(`\\sqrt[3]{${powE(it, 2).t}}`, `cbrt((${it.e})^2)`);
  return { f: E(`\\sqrt[3]{${it.t}}`, `(${it.e})^(1/3)`), D: [factorT(der, null, q(1, 3), den)], h: `\\sqrt[3]{f}=f^{1/3}\\;\\Rightarrow\\;\\frac{1}{3}f^{-2/3}f'`, wr: [[T(q(1, 3), null, den)]] };
});
add(4, 3, 'x·sqrt(ax+b)', (R) => {
  const a = R.i(1, 5), b = R.nz(-5, 5), it = pTE(lin(a, b)), sq = sqrtE(it);
  return { f: mulE(xE, sq), D: [T(1, sq), T(q(a, 2), xE, sq)], h: '(f\\,g)\'=f\'g+fg\'', wr: [[T(q(a, 2), null, sq)]] };
});
add(4, 2, 'sqrt(e^x+c)', (R) => {
  const a = R.i(1, 3), c = R.i(1, 6), ea = ex(kx(a)), it = E(`${ea.t}+${c}`, `${ea.e}+${c}`), sq = sqrtE(it);
  return { f: sq, D: [T(q(a, 2), ea, sq)], dom: [-1.5, 1.5], h: '\\left(\\sqrt{f}\\right)\'=\\frac{f\'}{2\\sqrt{f}}', wr: [[T(q(1, 2), null, sq)]] };
});

/* ===== BLOC 5. Logarítmiques ===== */
add(5, 1, 'k ln(ax+b)', (R, d) => {
  const a = d === 1 ? R.i(1, 6) : R.nz(-6, 6), b = R.i(-6, 6), k = d === 1 ? 1 : R.nz(-5, 5), it = pTE(lin(a, b));
  return { f: S([T(k, fn('ln', it))]), D: [T(k * a, null, it)], h: `(\\ln f)'=\\frac{f'}{f},\\quad (${it.t})'=${a}`, wr: [[T(k, null, it)]] };
});
add(5, 1, 'log_a', (R, d) => {
  const a = R.pick([2, 3, 5, 10, 7]), k = d === 1 ? 1 : R.nz(-4, 4);
  const sl = d === 1 ? 1 : R.i(1, 5), c0 = d === 1 ? 0 : R.nz(-4, 4), it = pTE(lin(sl, c0));
  const den = c0 === 0 && sl === 1 ? E(`x\\ln ${a}`, `x*log(${a})`) : E(`${LP(it.t)}\\ln ${a}`, `(${it.e})*log(${a})`);
  return { f: S([T(k, E(`\\log_{${a}}(${it.t})`, `log(${it.e})/log(${a})`))]), D: [T(k * sl, null, den)], h: '(\\log_a f)\'=\\frac{f\'}{f\\ln a}', wr: [[T(k * sl, null, it)], [T(k * sl, lnA(a), it)]] };
});
add(5, 2, 'ln(poly)', (R, d) => {
  const p = randPoly(R, d === 2 ? 2 : R.i(2, 4), R.nz(-3, 4), { max: 6 }), it = pTE(p), der = pDer(p);
  return { f: fn('ln', it), D: [factorT(der, null, 1, it)], h: `(\\ln f)'=\\frac{f'}{f},\\quad f'=${pT(der)}`, wr: [[T(1, null, it)]] };
});
add(5, 2, 'ln^n(ax+b)', (R) => {
  const a = R.i(1, 6), b = R.nz(-5, 5), n = R.i(2, 6), it = pTE(lin(a, b));
  return { f: fn('ln', it, n), D: [T(n * a, fn('ln', it, n - 1), it)], h: `(\\ln^n f)'=n\\ln^{n-1}(f)\\cdot\\frac{f'}{f}`, wr: [[T(n, fn('ln', it, n - 1))], [T(n, fn('ln', it, n - 1), it)]] };
});
add(5, 2, 'ln(e^ax+c)', (R) => {
  const a = R.nz(-3, 3), c = R.i(1, 6), ea = ex(kx(a)), it = E(`${ea.t}+${c}`, `${ea.e}+${c}`);
  return { f: fn('ln', it), D: [T(a, ea, it)], dom: [-1.5, 1.5], h: '(\\ln f)\'=\\frac{f\'}{f}', wr: [[T(1, null, it)]] };
});
add(5, 3, 'x^n ln x', (R) => {
  const n = R.i(1, 5), k = R.nz(-3, 4), lnx = fn('ln', xE);
  return { f: S([XT(k, n, lnx)]), D: [XT(k * n, n - 1, lnx), XT(k, n - 1)], dom: [0.3, 3], h: '(f\\,g)\'=f\'g+fg\',\\quad (\\ln x)\'=\\frac{1}{x}', wr: [[XT(k * n, n - 2)], [XT(k * n, n - 1, lnx)]] };
});
add(5, 3, 'ln(sqrt(poly))', (R) => {
  const p = randPoly(R, 2, R.i(1, 4), { max: 6 }), it = pTE(p), der = pDer(p);
  return { f: fn('ln', sqrtE(it)), D: [factorT(der, null, q(1, 2), it)], h: '\\ln\\sqrt{f}=\\frac{1}{2}\\ln f', wr: [[factorT(der, null, 1, it)]] };
});

/* ===== BLOC 6. Trigonomètriques ===== */
add(6, 1, 'trig(ax+b)', (R, d) => {
  const a = d === 1 ? R.i(1, 6) : R.nz(-6, 6), b = d === 1 ? 0 : R.nz(-4, 4), k = d === 1 ? 1 : R.nz(-6, 6);
  const ar = pTE(lin(a, b)), t = R.pick(d === 1 ? ['sin', 'cos', 'sin', 'cos', 'tan'] : ['sin', 'cos', 'tan']);
  if (t === 'sin') return { f: S([T(k, fn('sin', ar))]), D: [T(k * a, fn('cos', ar))], h: `(\\sin f)'=f'\\cos f,\\quad f'=${a}`, wr: [[T(-k * a, fn('cos', ar))], [T(k, fn('cos', ar))]] };
  if (t === 'cos') return { f: S([T(k, fn('cos', ar))]), D: [T(-k * a, fn('sin', ar))], h: `(\\cos f)'=-f'\\sin f,\\quad f'=${a}`, wr: [[T(k * a, fn('sin', ar))], [T(-k, fn('sin', ar))]] };
  return { f: S([T(k, fn('tan', ar))]), D: [T(k * a, null, fn('cos', ar, 2))], chk: fn('cos', ar).e, h: `(\\tan f)'=\\frac{f'}{\\cos^2 f},\\quad f'=${a}`, wr: [[T(k, null, fn('cos', ar, 2))], [T(-k * a, null, fn('sin', ar, 2))]] };
});
add(6, 2, 'trig(poly)', (R, d) => {
  const p = randPoly(R, d === 2 ? 2 : 3, R.nz(-3, 3), { max: 5 }), it = pTE(p), der = pDer(p);
  const t = R.pick(['sin', 'cos', 'tan']);
  if (t === 'sin') return { f: fn('sin', it), D: [factorT(der, fn('cos', it))], dom: [-1, 1], h: `(\\sin f)'=f'\\cos f,\\quad f'=${pT(der)}`, wr: [[T(1, fn('cos', it))]] };
  if (t === 'cos') return { f: fn('cos', it), D: [factorT(der, fn('sin', it), -1)], dom: [-1, 1], h: `(\\cos f)'=-f'\\sin f,\\quad f'=${pT(der)}`, wr: [[T(-1, fn('sin', it))], [factorT(der, fn('sin', it))]] };
  return { f: fn('tan', it), D: [factorT(der, null, 1, fn('cos', it, 2))], chk: fn('cos', it).e, h: `(\\tan f)'=\\frac{f'}{\\cos^2 f},\\quad f'=${pT(der)}`, wr: [[T(1, null, fn('cos', it, 2))]] };
});
add(6, 2, 'sin^n(ax)', (R) => {
  const n = R.i(2, 7), a = R.i(1, 4), ar = kx(a), isS = R.f() < 0.5;
  if (isS) return { f: fn('sin', ar, n), D: [T(n * a, mulE(fn('sin', ar, n - 1), fn('cos', ar)))], h: `(\\sin^n f)'=n\\sin^{n-1}(f)\\cos(f)\\,f'`, wr: [[T(n, fn('sin', ar, n - 1))], [T(n * a, fn('cos', ar, n - 1))]] };
  return { f: fn('cos', ar, n), D: [T(-n * a, mulE(fn('cos', ar, n - 1), fn('sin', ar)))], h: `(\\cos^n f)'=-n\\cos^{n-1}(f)\\sin(f)\\,f'`, wr: [[T(n * a, mulE(fn('cos', ar, n - 1), fn('sin', ar)))], [T(-n * a, fn('sin', ar, n - 1))]] };
});
add(6, 3, 'trig(f)', (R) => {
  const t = R.pick(['ln', 'exp', 'sqrt', 'inv']), isS = R.f() < 0.5, F1 = isS ? 'sin' : 'cos', F2 = isS ? 'cos' : 'sin', sg = isS ? 1 : -1;
  if (t === 'ln') { const L = fn('ln', xE); return { f: fn(F1, L), D: [T(sg, fn(F2, L), xE)], dom: [0.3, 4], h: '(\\ln x)\'=\\frac{1}{x}', wr: [[T(sg, fn(F2, L))]] }; }
  if (t === 'exp') { const a = R.nz(-2, 2), ee = ex(kx(a)); return { f: fn(F1, ee), D: [T(sg * a, mulE(ee, fn(F2, ee)))], dom: [-1.5, 1], h: `(${ee.t})'=${a === 1 ? '' : a === -1 ? '-' : a}${ee.t}`, wr: [[T(sg, fn(F2, ee))]] }; }
  if (t === 'sqrt') { const sq = sqrtE(xE); return { f: fn(F1, sq), D: [T(sg, fn(F2, sq), E('2\\sqrt{x}', '2*sqrt(x)'))], dom: [0.2, 4], h: '(\\sqrt{x})\'=\\frac{1}{2\\sqrt{x}}', wr: [[T(sg, fn(F2, sq))]] }; }
  const c = R.i(1, 4), u = E(`\\frac{${c}}{x}`, `${c}/x`);
  return { f: fn(F1, u), D: [T(-sg * c, fn(F2, u), X(2))], dom: [0.5, 3], h: `\\left(\\frac{${c}}{x}\\right)'=-\\frac{${c}}{x^2}`, wr: [[T(sg, fn(F2, u))]] };
});
add(6, 3, 'x^n·trig', (R) => {
  const n = R.i(1, 3), a = R.i(1, 4), ar = kx(a), isS = R.f() < 0.5;
  if (isS) return { f: mulE(X(n), fn('sin', ar)), D: [XT(n, n - 1, fn('sin', ar)), XT(a, n, fn('cos', ar))], h: '(f\\,g)\'=f\'g+fg\'', wr: [[XT(n * a, n - 1, fn('cos', ar))]] };
  return { f: mulE(X(n), fn('cos', ar)), D: [XT(n, n - 1, fn('cos', ar)), XT(-a, n, fn('sin', ar))], h: '(f\\,g)\'=f\'g+fg\'', wr: [[XT(-n * a, n - 1, fn('sin', ar))]] };
});

/* ===== BLOC 7. Arc-trigonomètriques ===== */
add(7, 1, 'arc(ax+b)', (R, d) => {
  const a = d === 1 ? R.i(1, 4) : R.nz(-5, 5), b = d === 1 ? R.i(-1, 1) : R.nz(-3, 3), k = d === 1 ? 1 : R.nz(-4, 4);
  const it = pTE(lin(a, b)), sq = E(`\\sqrt{1-${powE(it, 2).t}}`, `sqrt(1-(${it.e})^2)`), one = E(`1+${powE(it, 2).t}`, `1+(${it.e})^2`);
  const t = R.pick(['arcsin', 'arccos', 'arctan']);
  const r = [(-0.9 - b) / a, (0.9 - b) / a].sort((u, v) => u - v);
  if (t === 'arcsin') return { f: S([T(k, fn('arcsin', it))]), D: [T(k * a, null, sq)], dom: r, h: `(\\arcsin f)'=\\frac{f'}{\\sqrt{1-f^2}},\\quad f'=${a}`, wr: [[T(-k * a, null, sq)], [T(k, null, sq)]] };
  if (t === 'arccos') return { f: S([T(k, fn('arccos', it))]), D: [T(-k * a, null, sq)], dom: r, h: `(\\arccos f)'=-\\frac{f'}{\\sqrt{1-f^2}},\\quad f'=${a}`, wr: [[T(k * a, null, sq)], [T(-k, null, sq)]] };
  return { f: S([T(k, fn('arctan', it))]), D: [T(k * a, null, one)], dom: [-2, 2], h: `(\\arctan f)'=\\frac{f'}{1+f^2},\\quad f'=${a}`, wr: [[T(k, null, one)], [T(k * a, null, sq)]] };
});
add(7, 2, 'arc(f)', (R, d) => {
  const t = R.pick(d === 2 ? ['xn', 'exp', 'sqrt', 'asinx2'] : ['xn', 'exp', 'sqrt', 'asinx2', 'ln', 'acosexp']);
  if (t === 'xn') { const n = R.i(2, 4), xn = X(n); return { f: fn('arctan', xn), D: [T(n, X(n - 1), E(`1+x^{${2 * n}}`, `1+x^${2 * n}`))], dom: [-1.5, 1.5], h: `(x^{${n}})'=${n}x^{${n - 1}},\\; (x^{${n}})^2=x^{${2 * n}}`, wr: [[T(1, null, E(`1+x^{${2 * n}}`, `1+x^${2 * n}`))]] }; }
  if (t === 'exp') { const a = R.nz(-3, 3), ea = ex(kx(a)), den = E(`1+e^{${kx(2 * a).t}}`, `1+exp(${2 * a}x)`); return { f: fn('arctan', ea), D: [T(a, ea, den)], dom: [-1.2, 1.2], h: `(${ea.t})^2=e^{${kx(2 * a).t}}`, wr: [[T(1, null, den)]] }; }
  if (t === 'sqrt') return { f: fn('arctan', sqrtE(xE)), D: [T(1, null, E('2\\sqrt{x}(1+x)', '2*sqrt(x)*(1+x)'))], dom: [0.2, 4], h: '(\\sqrt{x})\'=\\frac{1}{2\\sqrt{x}},\\; (\\sqrt{x})^2=x', wr: [[T(1, null, E('1+x', '1+x'))]] };
  if (t === 'asinx2') { const isS = R.f() < 0.5, sq = E('\\sqrt{1-x^{4}}', 'sqrt(1-x^4)'); return { f: fn(isS ? 'arcsin' : 'arccos', X(2)), D: [T(isS ? 2 : -2, xE, sq)], dom: [-0.9, 0.9], h: '(x^2)^2=x^4,\\; (x^2)\'=2x', wr: [[T(isS ? 1 : -1, null, sq)], [T(isS ? 2 : -2, xE, E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)'))]] }; }
  if (t === 'ln') return { f: fn('arctan', fn('ln', xE)), D: [T(1, null, E('x(1+\\ln^{2}(x))', 'x*(1+log(x)^2)'))], dom: [0.3, 4], h: '(\\ln x)\'=\\frac{1}{x}', wr: [[T(1, null, E('1+\\ln^{2}(x)', '1+log(x)^2'))]] };
  return { f: fn('arccos', ex(xE)), D: [T(-1, E('e^{x}', 'exp(x)'), E('\\sqrt{1-e^{2x}}', 'sqrt(1-exp(2x))'))], dom: [-3, -0.3], h: '(e^x)^2=e^{2x}', wr: [[T(1, E('e^{x}', 'exp(x)'), E('\\sqrt{1-e^{2x}}', 'sqrt(1-exp(2x))'))]] };
});
add(7, 3, 'arc^n', (R) => {
  const n = R.i(2, 5), t = R.pick(['arcsin', 'arctan']);
  const den = t === 'arcsin' ? E('\\sqrt{1-x^{2}}', 'sqrt(1-x^2)') : E('1+x^{2}', '1+x^2');
  return { f: fn(t, xE, n), D: [T(n, fn(t, xE, n - 1), den)], dom: t === 'arcsin' ? [-0.9, 0.9] : [-2, 2], h: `\\left([f]^n\\right)'=n[f]^{n-1}f'`, wr: [[T(n, fn(t, xE, n - 1))]] };
});
add(7, 3, 'x·arctan', (R) => {
  const a = R.i(1, 3), ar = kx(a);
  return { f: mulE(xE, fn('arctan', ar)), D: [T(1, fn('arctan', ar)), T(a, xE, E(`1+${powE(ar, 2).t}`, `1+(${ar.e})^2`))], dom: [-2, 2], h: '(f\\,g)\'=f\'g+fg\'', wr: [[T(a, null, E(`1+${powE(ar, 2).t}`, `1+(${ar.e})^2`))]] };
});

/* ===== BLOC 8. Compostes I ===== */
add(8, 1, '(poly)^n', (R, d) => {
  const p = randPoly(R, R.i(3, 4), R.nz(-3, 3), { max: 4, dens: 0.5 }), it = pTE(p), n = R.i(2, d === 1 ? 6 : 9);
  return { f: powE(it, n), D: [factorT(pDer(p), powE(it, n - 1), n)], dom: [-1, 1], h: `f(x)=${it.t},\\; f'(x)=${pT(pDer(p))}`, wr: [[T(n, powE(it, n - 1))]] };
});
add(8, 2, 'ln^n(poly)', (R) => {
  const p = randPoly(R, 2, R.i(1, 3), { max: 5 }), it = pTE(p), n = R.i(2, 5);
  return { f: fn('ln', it, n), D: [factorT(pDer(p), fn('ln', it, n - 1), n, it)], h: `(\\ln^n f)'=n\\ln^{n-1}(f)\\,\\frac{f'}{f},\\quad f'=${pT(pDer(p))}`, wr: [[T(n, fn('ln', it, n - 1), it)], [T(n, fn('ln', it, n - 1))]] };
});
add(8, 1, 'ln(trig)', (R) => {
  const a = R.i(1, 4), ar = kx(a), t = R.pick(['sin', 'cos', 'sinn']);
  if (t === 'sin') return { f: fn('ln', fn('sin', ar)), D: [T(a, fn('cos', ar), fn('sin', ar))], chk: fn('sin', ar).e, h: '(\\ln f)\'=\\frac{f\'}{f}', wr: [[T(1, null, fn('sin', ar))], [T(1, fn('cos', ar), fn('sin', ar))]] };
  if (t === 'cos') return { f: fn('ln', fn('cos', ar)), D: [T(-a, fn('sin', ar), fn('cos', ar))], chk: fn('cos', ar).e, h: '(\\ln f)\'=\\frac{f\'}{f}', wr: [[T(a, fn('sin', ar), fn('cos', ar))], [T(1, null, fn('cos', ar))]] };
  const n = R.i(2, 6);
  return { f: fn('ln', fn('sin', ar, n)), D: [T(n * a, fn('cos', ar), fn('sin', ar))], chk: fn('sin', ar).e, h: `\\ln(\\sin^{${n}}u)=${n}\\ln(\\sin u)`, wr: [[T(1, null, fn('sin', ar, n))], [T(a, fn('cos', ar), fn('sin', ar))]] };
});
add(8, 3, 'trig^n(x^m)', (R) => {
  const n = R.i(2, 5), m = R.i(2, 3), xm = X(m), t = R.pick(['sin', 'cos', 'tan']);
  if (t === 'sin') return { f: fn('sin', xm, n), D: [XT(n * m, m - 1, mulE(fn('sin', xm, n - 1), fn('cos', xm)))], dom: [-1.2, 1.2], h: `\\text{Cadena: } (\\cdot)^{${n}} \\to \\sin \\to x^{${m}}`, wr: [[T(n, mulE(fn('sin', xm, n - 1), fn('cos', xm)))]] };
  if (t === 'cos') return { f: fn('cos', xm, n), D: [XT(-n * m, m - 1, mulE(fn('cos', xm, n - 1), fn('sin', xm)))], dom: [-1.2, 1.2], h: `\\text{Cadena: } (\\cdot)^{${n}} \\to \\cos \\to x^{${m}}`, wr: [[T(-n, mulE(fn('cos', xm, n - 1), fn('sin', xm)))]] };
  return { f: fn('tan', xm, n), D: [XT(n * m, m - 1, fn('tan', xm, n - 1))].map(tm => T(tm.c, tm.N, fn('cos', xm, 2))), dom: [-1, 1], chk: fn('cos', xm).e, h: `\\text{Cadena: } (\\cdot)^{${n}} \\to \\tan \\to x^{${m}}`, wr: [[T(n, fn('tan', xm, n - 1), fn('cos', xm, 2))]] };
});
add(8, 3, '(x^2/(x+c))^n', (R) => {
  const c = R.nz(-3, 3), n = R.i(2, 4), den = pTE(lin(1, c)), fr = fracTE(X(2), den);
  // (x^2/(x+c))' = (x^2+2cx)/(x+c)^2  →  n x^{2n-2}(x^2+2cx)/(x+c)^{n+1}
  const num = P([0, 2 * c, 1]);
  return { f: E(`${LP(fr.t)}^{${n}}`, `(${fr.e})^${n}`), D: [factorT(num, X(2 * n - 2), n, powE(den, n + 1))], h: `\\left([f]^n\\right)'=n[f]^{n-1}f',\\quad f=\\frac{x^2}{${den.t}}`, wr: [[T(n, X(2 * n - 2), powE(den, n - 1))]] };
});

/* ===== BLOC 9. Compostes II ===== */
add(9, 1, 'e^trig', (R, d) => {
  const a = R.i(1, d === 1 ? 2 : 4), ar = kx(a), isS = R.f() < 0.5;
  if (isS) { const e_ = ex(fn('sin', ar)); return { f: e_, D: [T(a, mulE(fn('cos', ar), e_))], h: '(e^{f})\'=f\'e^{f}', wr: [[T(1, e_)], [T(1, mulE(fn('cos', ar), e_))]] }; }
  const e_ = ex(fn('cos', ar)); return { f: e_, D: [T(-a, mulE(fn('sin', ar), e_))], h: '(e^{f})\'=f\'e^{f}', wr: [[T(a, mulE(fn('sin', ar), e_))], [T(1, e_)]] };
});
add(9, 2, 'trig(trig)', (R) => {
  const t = R.pick(['cs', 'sc', 'ss', 'cc']);
  const sx = fn('sin', xE), cx = fn('cos', xE);
  if (t === 'cs') return { f: fn('cos', sx), D: [T(-1, mulE(cx, fn('sin', sx)))], h: '(\\cos f)\'=-f\'\\sin f,\\; f=\\sin x', wr: [[T(-1, fn('sin', sx))], [T(-1, fn('sin', cx))]] };
  if (t === 'sc') return { f: fn('sin', cx), D: [T(-1, mulE(sx, fn('cos', cx)))], h: '(\\sin f)\'=f\'\\cos f,\\; f=\\cos x', wr: [[T(1, fn('cos', cx))], [T(1, mulE(sx, fn('cos', cx)))]] };
  if (t === 'ss') return { f: fn('sin', sx), D: [T(1, mulE(cx, fn('cos', sx)))], h: '(\\sin f)\'=f\'\\cos f,\\; f=\\sin x', wr: [[T(1, fn('cos', sx))], [T(1, fn('cos', cx))]] };
  return { f: fn('cos', cx), D: [T(1, mulE(sx, fn('sin', cx)))], h: '(\\cos f)\'=-f\'\\sin f,\\; f=\\cos x', wr: [[T(-1, fn('sin', cx))], [T(-1, mulE(sx, fn('sin', cx)))]] };
});
add(9, 1, 'sqrt(trig)', (R) => {
  const a = R.i(1, 3), ar = kx(a), isS = R.f() < 0.5;
  if (isS) { const sq = sqrtE(fn('sin', ar)); return { f: sq, D: [T(q(a, 2), fn('cos', ar), sq)], h: '\\left(\\sqrt{f}\\right)\'=\\frac{f\'}{2\\sqrt{f}}', wr: [[T(q(1, 2), null, sq)], [T(q(a, 2), null, sq)]] }; }
  const sq = sqrtE(fn('cos', ar)); return { f: sq, D: [T(q(-a, 2), fn('sin', ar), sq)], h: '\\left(\\sqrt{f}\\right)\'=\\frac{f\'}{2\\sqrt{f}}', wr: [[T(q(1, 2), null, sq)], [T(q(a, 2), fn('sin', ar), sq)]] };
});
add(9, 3, 'trig(sqrt(poly))', (R) => {
  const p = randPoly(R, 2, 1, { max: 5 }), it = pTE(p), der = pDer(p), sq = sqrtE(it), isS = R.f() < 0.5;
  const F1 = isS ? 'sin' : 'cos', F2 = isS ? 'cos' : 'sin', sg = isS ? 1 : -1;
  return { f: fn(F1, sq), D: [factorT(der, fn(F2, sq), q(sg, 2), sq)], h: `\\text{Tres capes: } ${isS ? '\\sin' : '\\cos'} \\to \\sqrt{\\cdot} \\to ${it.t}`, wr: [[T(sg, fn(F2, sq))], [T(q(sg, 2), fn(F2, sq), sq)]] };
});
add(9, 3, 'cos((x+c)/x)', (R) => {
  const c = R.nz(-4, 4), isS = R.f() < 0.5, u = E(`\\frac{${pT(lin(1, c))}}{x}`, `(x+(${c}))/x`);
  // ((x+c)/x)' = -c/x^2
  if (isS) return { f: fn('sin', u), D: [T(-c, fn('cos', u), X(2))], dom: [0.4, 3], h: `\\frac{${pT(lin(1, c))}}{x}=1${c > 0 ? '+' : '-'}\\frac{${Math.abs(c)}}{x}`, wr: [[T(1, fn('cos', u))]] };
  return { f: fn('cos', u), D: [T(c, fn('sin', u), X(2))], dom: [0.4, 3], h: `\\frac{${pT(lin(1, c))}}{x}=1${c > 0 ? '+' : '-'}\\frac{${Math.abs(c)}}{x}`, wr: [[T(-1, fn('sin', u))]] };
});
add(9, 2, 'e^(f)·g', (R) => {
  const a = R.nz(-3, 3), b = R.i(1, 3), ea = ex(kx(a)), isS = R.f() < 0.5;
  const s = fn(isS ? 'sin' : 'cos', kx(b)), c = fn(isS ? 'cos' : 'sin', kx(b));
  return { f: mulE(ea, s), D: [T(a, mulE(ea, s)), T(isS ? b : -b, mulE(ea, c))], dom: [-1.5, 1.5], h: '(f\\,g)\'=f\'g+fg\'', wr: [[T(isS ? a * b : -a * b, mulE(ea, c))]] };
});

/* ===== BLOC 10. Compostes III ===== */
add(10, 1, '(ax+b)ln(ax+b)', (R) => {
  const a = R.i(1, 4), b = R.nz(-4, 4), it = pTE(lin(a, b));
  return { f: mulE(par(it), fn('ln', it)), D: [T(a, fn('ln', it)), T(a)], h: '(f\\,g)\'=f\'g+fg\'', wr: [[T(a, null, it)], [T(a, fn('ln', it))]] };
});
add(10, 1, 'x^n/ln x', (R) => {
  const n = R.i(1, 3), L = fn('ln', xE);
  // (x^n/ln x)' = x^{n-1}(n ln x - 1)/ln^2 x
  const num = n === 1 ? E(`\\ln(x)-1`, 'log(x)-1') : E(`x^{${n - 1}}(${n}\\ln(x)-1)`.replace('x^{1}', 'x'), `x^${n - 1}*(${n}*log(x)-1)`);
  return { f: fracTE(X(n), L), D: [T(1, num, fn('ln', xE, 2))], dom: [1.3, 4], h: '\\left(\\frac{f}{g}\\right)\'=\\frac{f\'g-fg\'}{g^2}', wr: [[XT(n, n)]] };
});
add(10, 2, '(ax+b)^n·c^x', (R) => {
  const a = R.i(1, 3), b = R.nz(-3, 3), n = R.i(2, 4), c = R.pick([2, 3, 5]), it = pTE(lin(a, b)), cx = E(`${c}^{x}`, `${c}^x`);
  return { f: mulE(powE(it, n), cx), D: [T(n * a, mulE(powE(it, n - 1), cx)), T(1, mulE(powE(it, n), cx, lnA(c)))], dom: [-1, 1], h: '(f\\,g)\'=f\'g+fg\',\\quad (a^x)\'=a^x\\ln a', wr: [[T(n * a, mulE(powE(it, n - 1), cx, lnA(c)))]] };
});
add(10, 2, 'k sin(x^2)+m sin^2(x)', (R) => {
  const k = R.nz(-4, 4), m = R.nz(-4, 4), isS = R.f() < 0.5;
  if (isS) return { f: S([T(k, fn('sin', X(2))), T(m, fn('sin', xE, 2))]), D: [T(2 * k, mulE(xE, fn('cos', X(2)))), T(2 * m, mulE(fn('sin', xE), fn('cos', xE)))], h: '\\sin(x^2)\\neq\\sin^2(x)', wr: [[T(k, fn('cos', X(2))), T(2 * m, fn('sin', xE))]] };
  return { f: S([T(k, fn('cos', X(2))), T(m, fn('cos', xE, 2))]), D: [T(-2 * k, mulE(xE, fn('sin', X(2)))), T(-2 * m, mulE(fn('cos', xE), fn('sin', xE)))], h: '\\cos(x^2)\\neq\\cos^2(x)', wr: [[T(-k, fn('sin', X(2))), T(-2 * m, fn('cos', xE))]] };
});
add(10, 3, 'potencial-exponencial', (R) => {
  const t = R.pick(['xax', 'xsin', 'xx2', 'xlnx']);
  const L = fn('ln', xE);
  if (t === 'xax') { const a = R.i(2, 4); const f = E(`x^{${a}x}`, `x^(${a}x)`); return { f, D: [T(a, mulE(f, E('(\\ln(x)+1)', 'log(x)+1')))], dom: [0.3, 2.5], h: `\\ln y=${a}x\\ln x`, wr: [[T(a, mulE(xE, E(`x^{${a}x-1}`, `x^(${a}x-1)`)))], [T(1, mulE(f, E('(\\ln(x)+1)', 'log(x)+1')))]] }; }
  if (t === 'xsin') { const f = E('x^{\\sin(x)}', 'x^sin(x)'); return { f, D: [T(1, mulE(f, E('\\left(\\cos(x)\\ln(x)+\\frac{\\sin(x)}{x}\\right)', 'cos(x)*log(x)+sin(x)/x')))], dom: [0.3, 3], h: '\\ln y=\\sin(x)\\ln(x)', wr: [[T(1, mulE(fn('sin', xE), E('x^{\\sin(x)-1}', 'x^(sin(x)-1)')))], [T(1, mulE(f, E('\\cos(x)\\ln(x)', 'cos(x)*log(x)')))]] }; }
  if (t === 'xx2') { const f = E('x^{x^{2}}', 'x^(x^2)'); return { f, D: [T(1, mulE(f, E('(2x\\ln(x)+x)', '2x*log(x)+x')))], dom: [0.3, 1.8], h: '\\ln y=x^2\\ln x', wr: [[T(1, mulE(X(2), E('x^{x^{2}-1}', 'x^(x^2-1)')))], [T(2, mulE(xE, f, L))]] }; }
  const f = E('x^{\\ln(x)}', 'x^log(x)'); return { f, D: [T(2, mulE(f, L), xE)], dom: [0.4, 3], h: '\\ln y=\\ln^2(x)', wr: [[T(1, mulE(L, E('x^{\\ln(x)-1}', 'x^(log(x)-1)')))], [T(1, mulE(f, L), xE)]] };
});
add(10, 3, 'ln(sqrt x + e^ax)', (R) => {
  const a = R.i(1, 3), ea = ex(kx(a)), it = E(`\\sqrt{x}+${ea.t}`, `sqrt(x)+${ea.e}`);
  const num = E(`\\frac{1}{2\\sqrt{x}}+${a === 1 ? '' : a}${ea.t}`, `1/(2*sqrt(x))+${a}*${ea.e}`);
  return { f: fn('ln', it), D: [T(1, num, it)], dom: [0.2, 2], h: '(\\ln f)\'=\\frac{f\'}{f}', wr: [[T(1, null, it)]] };
});

/* =========================================================================
   Generació de problemes
   ========================================================================= */
const BASE_RATING = (bloc, d) => 800 + 120 * (bloc - 1) + 250 * (d - 1);
const DOMS = [[-2, 2], [0.3, 2.5], [-2.5, -0.3], [-1, 1], [0.2, 1], [1, 3], [-0.8, 0.8], [2, 4], [-4, -2], [3, 6], [-0.5, 0.5], [0.05, 0.4], [-0.4, -0.05]];

function domOK(p, dom) {
  if (p.cplx) return true;
  const fc = compile(p.f.e), dc = compile(S(p.D).e), cc = p.chk ? compile(p.chk) : null;
  let s0 = 0;
  for (let i = 0; i <= 48; i++) {
    const x = dom[0] + (dom[1] - dom[0]) * i / 48;
    const a = evalAt(fc, x), b = evalAt(dc, x);
    if (!a || !b || Math.abs(a[0]) > 1e7 || Math.abs(b[0]) > 1e6) return false;
    if (cc) { const c = evalAt(cc, x); if (!c || Math.abs(c[0]) < 0.05) return false; const s = Math.sign(c[0]); if (s0 && s !== s0) return false; s0 = s; }
  }
  return true;
}
function makeProblem(bloc, d, seed) {
  const R = rng(seed);
  const pool = G[bloc].filter(g => g.d <= d);
  for (let i = 0; i < 40; i++) {
    const g = R.pick(pool);
    let out = null;
    try { out = g.g(R, d); } catch (e) { out = null; }
    if (!out) continue;
    let dom = out.dom && domOK(out, out.dom) ? out.dom : null;
    if (!dom) dom = DOMS.find(dd => domOK(out, dd)) || null;
    if (!dom) continue;
    return finish({ ...out, dom, bloc, d, gen: g.name, key: `${bloc}:${d}:${seed}` });
  }
  throw new Error('no problem for bloc ' + bloc);
}
function pdfProblem(i) {
  const p = PDF[i];
  const B = BLOCS[p.bloc - 1];
  return finish({ ...p, dom: p.dom || [-2, 2], gen: 'pdf', key: p.id, pdf: p.n, h: p.h || B.theory[1] });
}
function finish(p) {
  p.Ds = S(p.D);
  p.solT = `y'=${p.Ds.t}`;
  p.intT = `y=${p.f.t}`;
  p.rating = BASE_RATING(p.bloc, p.d);
  return p;
}

/* =========================================================================
   Comprovació numèrica
   ========================================================================= */
let M = null; // mathjs
function setMath(m) { M = m; }
const cache = new Map();
function compile(expr) {
  if (cache.has(expr)) return cache.get(expr);
  const c = M.compile(expr); cache.set(expr, c); return c;
}
// valor de l'expressió a x → [re, im] (null si no existeix; en mode real, null si és complex)
function evalAt(c, x, cplx) {
  try {
    const v = c.evaluate({ x });
    if (typeof v === 'number') return isFinite(v) ? [v, 0] : null;
    if (v && typeof v === 'object' && 're' in v) {
      if (!isFinite(v.re) || !isFinite(v.im)) return null;
      if (!cplx) return Math.abs(v.im) > 1e-9 * (1 + Math.abs(v.re)) ? null : [v.re, 0];
      return [v.re, v.im];
    }
    return null;
  } catch (e) { return null; }
}
function samplePoints(dom, n) {
  const [a, b] = dom, pts = [];
  for (let i = 0; i < n; i++) pts.push(a + (b - a) * (i + 0.5 + 0.3 * Math.sin(i * 7.13)) / n);
  return pts;
}
// g(x) == ref(x) als punts del domini?
function sameValues(gc, rc, dom, cplx, n) {
  const pts = samplePoints(dom, n || 16); let valid = 0, miss = 0;
  for (const x of pts) {
    const b = evalAt(rc, x, cplx); if (!b) continue;
    const a = evalAt(gc, x, cplx); if (!a) { miss++; continue; }
    valid++;
    const sc = 1 + Math.hypot(b[0], b[1]);
    if (Math.hypot(a[0] - b[0], a[1] - b[1]) > 1e-6 * sc) return { ok: false, valid, miss };
  }
  return { ok: valid >= 5 && miss <= 2, valid, miss };
}
// derivada numèrica (per a tests)
function numDeriv(fc, x, cplx) {
  const h = 1e-4 * Math.max(1, Math.abs(x));
  const v = [x + h, x - h, x + 2 * h, x - 2 * h].map(t => evalAt(fc, t, cplx));
  if (v.some(z => !z)) return null;
  return [0, 1].map(k => (8 * (v[0][k] - v[1][k]) - (v[2][k] - v[3][k])) / (12 * h));
}

/* ---------- Normalització d'entrada de l'usuari ---------- */
const VOCAB = [
  ['arcsin', 'asin'], ['arcsen', 'asin'], ['asin', 'asin'], ['arccos', 'acos'], ['acos', 'acos'], ['arctan', 'atan'], ['arctg', 'atan'], ['atan', 'atan'],
  ['sqrt', 'sqrt'], ['arrel', 'sqrt'], ['cbrt', 'cbrt'], ['cotg', 'cot'], ['cosec', 'csc'], ['sin', 'sin'], ['sen', 'sin'], ['cos', 'cos'], ['tan', 'tan'], ['tg', 'tan'],
  ['cot', 'cot'], ['sec', 'sec'], ['csc', 'csc'], ['ln', 'log'], ['log', 'LGT'], ['exp', 'exp'], ['abs', 'abs'], ['pi', 'pi'], ['e', 'e'], ['x', 'x'],
];
const FUNCS = ['asin', 'acos', 'atan', 'sqrt', 'cbrt', 'cot', 'csc', 'sin', 'cos', 'tan', 'sec', 'log', 'LGT', 'exp', 'abs'];
function splitWord(w) {
  const out = []; let i = 0;
  while (i < w.length) {
    let found = null;
    for (const [a, b] of VOCAB) if (w.startsWith(a, i) && (!found || a.length > found[0].length)) found = [a, b];
    if (!found) throw new Error(`No entenc «${w.slice(i)}»`);
    out.push(found[1]); i += found[0].length;
  }
  return out;
}
function matchParen(s, i) { let dep = 0; for (let j = i; j < s.length; j++) { if (s[j] === '(') dep++; else if (s[j] === ')') { dep--; if (!dep) return j; } } return -1; }
function normalize(input) {
  let s = input.trim();
  if (!s) throw new Error('Escriu la derivada');
  s = s.replace(/^\s*(y\s*'|f\s*'\s*\(\s*x\s*\)|dy\s*\/\s*dx)\s*=\s*/i, '');
  s = s.replace(/[−–]/g, '-').replace(/[·×⋅]/g, '*').replace(/÷/g, '/').replace(/π/g, 'pi').replace(/√/g, 'sqrt').replace(/∛/g, 'cbrt')
    .replace(/²/g, '^2').replace(/³/g, '^3').replace(/\{/g, '(').replace(/\}/g, ')').replace(/\[/g, '(').replace(/\]/g, ')').replace(/\\/g, '').replace(/\*\*/g, '^');
  s = s.toLowerCase();
  // paraules -> tokens
  s = s.replace(/[a-z]+/g, w => ' ' + splitWord(w).join(' ') + ' ');
  // fn^n(arg) -> (fn(arg))^n
  const fre = new RegExp(`\\b(${FUNCS.join('|')})\\s*\\^\\s*(\\d+|\\([^()]*\\))\\s*`, 'g');
  let guard = 0, m;
  while ((m = fre.exec(s)) && guard++ < 20) {
    const start = m.index, after = start + m[0].length;
    let argEnd, arg;
    if (s[after] === '(') { argEnd = matchParen(s, after); if (argEnd < 0) throw new Error('Parèntesis desaparellats'); arg = s.slice(after, argEnd + 1); }
    else { const mm = /^\s*([0-9.]*\s*x|[0-9.]+)/.exec(s.slice(after)); if (!mm) throw new Error('Falta l\'argument de ' + m[1]); argEnd = after + mm[0].length - 1; arg = '(' + mm[1] + ')'; }
    s = s.slice(0, start) + `(${m[1]}${arg})^${m[2]}` + s.slice(argEnd + 1);
    fre.lastIndex = 0;
  }
  // fn x -> fn(x)
  s = s.replace(new RegExp(`\\b(${FUNCS.join('|')})\\s+(?!\\()([0-9.]*\\s*x(?:\\s*\\^\\s*[0-9]+)?|[0-9.]+)`, 'g'), '$1($2)');
  // |...| -> abs(...)
  let out = '', open = 0;
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    if (ch !== '|') { out += ch; continue; }
    const prev = out.replace(/\s+$/, '').slice(-1);
    const isOpen = !open || /^$|[+\-*/^(,]/.test(prev);
    if (isOpen) { out += 'abs('; open++; } else { out += ')'; open--; }
  }
  if (open) throw new Error('Barres de valor absolut desaparellades');
  s = out;
  // fn fn2(...) -> fn(fn2(...))
  const ffre = new RegExp(`\\b(${FUNCS.join('|')})\\s+(${FUNCS.join('|')})\\s*\\(`);
  guard = 0;
  while ((m = ffre.exec(s)) && guard++ < 20) {
    const openIdx = m.index + m[0].length - 1, close = matchParen(s, openIdx);
    if (close < 0) throw new Error('Parèntesis desaparellats');
    s = s.slice(0, m.index) + `${m[1]}(${m[2]}${s.slice(openIdx, close + 1)})` + s.slice(close + 1);
  }
  // multiplicació implícita amb espais -> explícita
  s = s.replace(/([0-9A-Za-z_.)]+)\s+(?=[0-9A-Za-z(])/g, (mm, left) => (FUNCS.includes(left) ? left : left + '*'));
  s = s.replace(/\s+/g, '').replace(/\bLGT\b/g, 'log10');
  return s;
}
function parseUser(input) {
  const s = normalize(input);
  let node;
  try { node = M.parse(s); } catch (e) { throw new Error('Expressió mal escrita'); }
  node.traverse((n, path, parent) => {
    if (n.isSymbolNode && !['x', 'e', 'pi'].includes(n.name) && !(parent && parent.isFunctionNode && path === 'fn')) throw new Error(`No entenc «${n.name}»`);
    if (n.isFunctionNode && !FUNCS.concat(['log10']).includes(n.fn.name)) throw new Error(`Falta un signe de multiplicar a «${n.fn.name}(…)»`);
  });
  const c = node.compile();
  const tex = node.toTex({ parenthesis: 'auto', implicit: 'hide' })
    .replace(/\\sin\^\{-1\}/g, '\\arcsin').replace(/\\cos\^\{-1\}/g, '\\arccos').replace(/\\tan\^\{-1\}/g, '\\arctan')
    .replace(/(\d)\s*\\cdot\s*(?=[A-Za-z\\{(])/g, '$1');
  return { s, node, c, tex };
}
function checkAnswer(problem, input) {
  let parsed;
  try { parsed = parseUser(input); } catch (e) { return { status: 'error', msg: e.message.replace(/^.*?:\s*/, '') }; }
  const r = sameValues(parsed.c, compile(problem.Ds.e), problem.dom, !!problem.cplx);
  if (r.ok) return { status: 'ok', tex: parsed.tex };
  if (r.valid < 5 || r.miss > 2) return { status: 'wrong', tex: parsed.tex, msg: 'La teva expressió no està definida on sí que ho està la derivada (revisa arrels, logaritmes...).' };
  return { status: 'wrong', tex: parsed.tex };
}

/* ---------- Opcions de test (distractors) ---------- */
function choices(p, seed) {
  const R = rng(seed ^ 0x9e3779b9);
  const base = p.D;
  const cands = [];
  (p.wr || []).forEach(w => cands.push(w));
  const mod = (fnc) => base.map((t, i) => fnc(t, i));
  if (base.length) {
    cands.push(mod((t, i) => (i === 0 ? T(t.c.neg(), t.N, t.D) : t)));
    cands.push(mod((t, i) => (i === 0 ? T(t.c.mul(2), t.N, t.D) : t)));
    cands.push(mod((t, i) => (i === 0 ? T(t.c.div(2), t.N, t.D) : t)));
    if (base.length > 1) { cands.push(mod((t, i) => (i === 1 ? T(t.c.neg(), t.N, t.D) : t))); cands.push([base[0]]); cands.push(base.slice(1)); }
    cands.push(mod(t => T(t.c.mul(3), t.N, t.D)));
    cands.push(mod((t, i) => (i === 0 ? T(t.c.mul(q(1, 3)), t.N, t.D) : t)));
  }
  // barreja, mantenint primer els errors típics
  const wrs = p.wr || [];
  for (let i = cands.length - 1; i > 0; i--) { const j = Math.floor(R.f() * (i + 1)); [cands[i], cands[j]] = [cands[j], cands[i]]; }
  cands.sort((a, b) => (wrs.includes(b) ? 1 : 0) - (wrs.includes(a) ? 1 : 0));
  cands.push([...base, T(1)], [...base, T(-1, xE)], [T(1, xE)], [T(2)]); // reserva
  const chosen = [p.Ds];
  for (const c of cands) {
    if (chosen.length >= 4) break;
    const s = S(c);
    if (chosen.some(o => o.t === s.t || sameFn(o.e, s.e, p.dom, p.cplx))) continue;
    chosen.push(s);
  }
  const opts = chosen.map((s, i) => ({ t: s.t, correct: i === 0 }));
  for (let i = opts.length - 1; i > 0; i--) { const j = Math.floor(R.f() * (i + 1)); [opts[i], opts[j]] = [opts[j], opts[i]]; }
  return opts;
}
function sameFn(e1, e2, dom, cplx) {
  const c1 = compile(e1), c2 = compile(e2); let n = 0;
  for (const x of samplePoints(dom, 9)) {
    const a = evalAt(c1, x, cplx), b = evalAt(c2, x, cplx);
    if (!a || !b) continue; n++;
    if (Math.hypot(a[0] - b[0], a[1] - b[1]) > 1e-6 * (1 + Math.hypot(b[0], b[1]))) return false;
  }
  return true; // si no hi ha cap diferència (o no es pot avaluar), es descarta
}

const API = { rng, Q, q, S, T, BLOCS, PDF, G, VID, makeProblem, pdfProblem, setMath, compile, evalAt, numDeriv, sameValues, checkAnswer, choices, normalize, parseUser, BASE_RATING, sameFn };
if (typeof module !== 'undefined' && module.exports) module.exports = API; else root.Core = API;
})(typeof window !== 'undefined' ? window : globalThis);
