// Checks of the model in multiwell-walkers.html: the potential satisfies the hypotheses, the network
// coefficients, the lattice, the embedded curve, the theorem's first correction, and the walk.
// Run: node verify_multiwell.js   (about two minutes)
const fs = require('fs'), path = require('path');
const js = fs.readFileSync(path.join(__dirname, 'multiwell-walkers.html'), 'utf8').split('<script>')[1].split('</script>')[0];
const src = js.slice(js.indexOf('// ---- model'), js.indexOf('// ---- view'));
const M = new Function(src + '\nreturn { makePotential, buildU, network, minimumData, saddleData, gaussG, derivs, ringJet, newton, makeLattice, latticeSolve, latticeExact, enterV, clusterOf, setting, makeWalk, advance, estimates, DELTA, DL, BOX, EPS_GRID, CURVE };')();
let ok = true;
const report = (name, pass, detail) => { ok = ok && pass; console.log((pass ? 'PASS ' : 'FAIL ') + name + ': ' + detail); };
const pots = { 0: M.makePotential(0), 0.4: M.makePotential(0.4) };

// 1. hypotheses: Morse with exactly seven critical points, three index-one saddles at one height H, the right depths
for (const g of [0, 0.4]) {
  const P = pots[g], n = 700, L = 2.4, F = new Float64Array((n + 1) ** 2), cand = [];
  for (let j = 0; j <= n; j++) for (let i = 0; i <= n; i++) { const q = P.jet(-L + 2 * L * i / n, -L + 2 * L * j / n); F[j * (n + 1) + i] = q[0] * q[0] + q[1] * q[1]; }
  for (let j = 1; j < n; j++) for (let i = 1; i < n; i++) {
    const v = F[j * (n + 1) + i]; let lm = v < 0.5;
    for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [-1, -1], [1, -1], [-1, 1]]) if (F[(j + b) * (n + 1) + i + a] < v) lm = false;
    if (lm) cand.push(M.newton(P.jet, -L + 2 * L * i / n, -L + 2 * L * j / n));
  }
  const crit = [];
  for (const c of cand) { const q = P.jet(c[0], c[1]); if (Math.hypot(q[0], q[1]) < 1e-9 && !crit.some((d) => Math.hypot(d[0] - c[0], d[1] - c[1]) < 1e-6)) crit.push(c); }
  const kinds = crit.map((c) => { const q = P.jet(c[0], c[1]), det = q[2] * q[4] - q[3] * q[3]; return { c, det, idx: det < 0 ? 1 : q[2] > 0 ? 0 : 2, U: P.U(c[0], c[1]) }; });
  const mins = kinds.filter((k) => k.idx === 0), sads = kinds.filter((k) => k.idx === 1), maxs = kinds.filter((k) => k.idx === 2);
  const minDet = Math.min(...kinds.map((k) => Math.abs(k.det)));
  report('gamma=' + g + ': seven nondegenerate critical points', kinds.length === 7 && mins.length === 3 && sads.length === 3 && maxs.length === 1 && minDet > 1, 'found ' + kinds.length + ' (min ' + mins.length + ', saddle ' + sads.length + ', max ' + maxs.length + '), min |det D2U| ' + minDet.toFixed(2));
  const Hs = sads.map((k) => k.U), spread = Math.max(...Hs) - Math.min(...Hs);
  report('gamma=' + g + ': saddles at one height, maximum above it', spread < 1e-12 && maxs[0].U > P.H + 0.5, 'spread ' + spread.toExponential(1) + ', H = ' + P.H.toFixed(6) + ', max at ' + maxs[0].U.toFixed(4));
  const uu = P.U(...P.mins[0]), uv = P.U(...P.mins[1]), uD = P.U(...P.mins[2]);
  report('gamma=' + g + ': depths', Math.abs(P.H - P.h - M.DELTA) < 1e-12 && Math.abs(uu - uD) < 1e-12 && (g === 0 ? Math.abs(uv - uu) < 1e-12 : uv > uu + 0.5 && uv < P.H - 0.3), 'H - h = ' + (P.H - P.h).toFixed(14) + ', U(m_v) - h = ' + (uv - uu).toFixed(4) + ', H - U(m_v) = ' + (P.H - uv).toFixed(4));
  // {U < H} has exactly three components, one per sector, each containing one minimum. There is no critical value in [H - 1e-3, H),
  // so these are the components of {U < H - 1e-3}, which a grid can resolve: the two cones of {U < H} touch at each saddle.
  const HC = P.H - 1e-3;
  const m = 760, h = 3.8 / (m - 1), lab = new Int32Array(m * m).fill(-1); let comps = 0; const sizes = [];
  for (let s0 = 0; s0 < m * m; s0++) {
    if (lab[s0] >= 0 || P.U(-1.9 + (s0 % m) * h, -1.9 + ((s0 / m) | 0) * h) >= HC) continue;
    const st = [s0]; lab[s0] = comps; let sz = 0;
    while (st.length) { const s = st.pop(); sz++; const i = s % m, j = (s / m) | 0; for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const I = i + a, J = j + b; if (I < 0 || J < 0 || I >= m || J >= m) continue; const t = J * m + I; if (lab[t] < 0 && P.U(-1.9 + I * h, -1.9 + J * h) < HC) { lab[t] = comps; st.push(t); } } }
    sizes.push(sz); comps++;
  }
  const big = sizes.filter((z) => z > 50).length, minComp = P.mins.map((q) => lab[Math.round((q[1] + 1.9) / h) * m + Math.round((q[0] + 1.9) / h)]);
  // the sector labels used by the walk agree with these components
  let mism = 0; for (let s = 0; s < m * m; s += 7) { const x = -1.9 + (s % m) * h, y = -1.9 + ((s / m) | 0) * h, c = M.clusterOf(P, x, y); if (lab[s] >= 0 && c >= 0 && c < 3 && lab[s] !== minComp[c]) mism++; }
  report('gamma=' + g + ': three clusters, one minimum each, matching the sector labels', comps === 3 && big === 3 && new Set(minComp).size === 3 && mism === 0, 'components ' + comps + ', sizes ' + sizes.join(', ') + ', label mismatches ' + mism);
  // growth: U >= |x|^2 - C and |grad U|^2/4 - Delta U/2 >= 1 for |x| >= 2.5
  let worst = Infinity, wg = Infinity;
  for (let r = 2.5; r <= 30; r *= 1.07) for (let a = 0; a < 2 * Math.PI; a += 0.05) { const x = r * Math.cos(a), y = r * Math.sin(a), q = P.jet(x, y); wg = Math.min(wg, (q[0] ** 2 + q[1] ** 2) / 4 - (q[2] + q[4]) / 2); worst = Math.min(worst, P.U(x, y) - (x * x + y * y)); }
  report('gamma=' + g + ': growth conditions', wg >= 1 && worst > -10, 'min of |grad|^2/4 - Lap/2 on r >= 2.5: ' + wg.toFixed(1) + '; min of U - |x|^2: ' + worst.toFixed(2));
}

// 2. derivatives: finite differences against exact ones for the ring (gamma = 0), and stability for gamma = 0.4
{
  const P = pots[0], b = P.beta;
  const exact3 = (x, y) => [[[24 * x - 6 * b, 8 * y], [8 * y, 8 * x + 6 * b]], [[8 * y, 8 * x + 6 * b], [8 * x + 6 * b, 24 * y]]];
  const exact4 = [[[[24, 0], [0, 8]], [[0, 8], [8, 0]]], [[[0, 8], [8, 0]], [[8, 0], [0, 24]]]];
  let e3 = 0, e4 = 0;
  for (const q of [...P.mins, ...P.Z]) { const [D3, D4] = M.derivs(P, q[0], q[1]), X3 = exact3(q[0], q[1]); for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) for (let k = 0; k < 2; k++) { e3 = Math.max(e3, Math.abs(D3[i][j][k] - X3[i][j][k])); for (let l = 0; l < 2; l++) e4 = Math.max(e4, Math.abs(D4[i][j][k][l] - exact4[i][j][k][l])); } }
  report('third and fourth derivatives, exact for the ring', e3 < 1e-6 && e4 < 1e-5, 'max error ' + e3.toExponential(1) + ', ' + e4.toExponential(1));
  const Q = pots[0.4];
  // halve every difference step by rescaling coordinates: U(x) -> U(2 x') has derivatives scaled by powers of 2
  const S2 = { ...Q, U: (x, y) => Q.U(x / 2, y / 2), jet: (x, y) => { const j = Q.jet(x / 2, y / 2); return [j[0] / 2, j[1] / 2, j[2] / 4, j[3] / 4, j[4] / 4]; } };
  let dmax = 0;
  for (const q of [...Q.mins, ...Q.Z]) { const [A3, A4] = M.derivs(Q, q[0], q[1]), [B3, B4] = M.derivs(S2, 2 * q[0], 2 * q[1]); for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) for (let k = 0; k < 2; k++) { dmax = Math.max(dmax, Math.abs(A3[i][j][k] - 8 * B3[i][j][k]) / 10); for (let l = 0; l < 2; l++) dmax = Math.max(dmax, Math.abs(A4[i][j][k][l] - 16 * B4[i][j][k][l]) / 40); } }
  // what the network uses: G(x; C) at the minimum of u and at the saddles, with the steps halved
  let dG = 0;
  for (const q of [Q.mins[0], ...Q.Z]) {
    const j = Q.jet(q[0], q[1]), det = j[2] * j[4] - j[3] * j[3], C = [[j[4] / det, -j[3] / det], [-j[3] / det, j[2] / det]];
    const [A3, A4] = M.derivs(Q, q[0], q[1]), [B3, B4] = M.derivs(S2, 2 * q[0], 2 * q[1]);
    const sc3 = B3.map((a) => a.map((b) => b.map((v) => 8 * v))), sc4 = B4.map((a) => a.map((b) => b.map((c) => c.map((v) => 16 * v))));
    dG = Math.max(dG, Math.abs(M.gaussG(A3, A4, C) - M.gaussG(sc3, sc4, C)));
  }
  report('derivatives for gamma = 0.4 stable under halving the steps', dmax < 1e-4 && dG < 1e-5, 'max relative change of D3, D4 ' + dmax.toExponential(1) + '; of G(x; C) at the minimum and saddles ' + dG.toExponential(1));
}

// 3. the first-coefficient formulas on the quartic double well U = (s^2 - 1)^2/4 + y^2/2: a1 - b1 = 3/2
{
  const U = (x, y) => (x * x - 1) ** 2 / 4 + y * y / 2, jet = (x, y) => [x * (x * x - 1), y, 3 * x * x - 1, 0, 1];
  const Q = { U, jet }, a = M.minimumData(Q, [-1, 0]), s = M.saddleData(Q, [0, 0]);
  report('quartic double well: a1 = 3/4, b1 = -3/4, c1 = 3/2', Math.abs(a.a1 - 0.75) < 1e-6 && Math.abs(s.b1 + 0.75) < 1e-6, 'a1 ' + a.a1.toFixed(8) + ', b1 ' + s.b1.toFixed(8) + ', a1 - b1 ' + (a.a1 - s.b1).toFixed(8));
  // a cubic saddle term, against the R_z formula done by hand: U = -s^2/2 + y^2/2 + c s y^2, so M_11 = c, M_00 = M_01 = 0
  const c = 0.3, U2 = (x, y) => -x * x / 2 + y * y / 2 + c * x * y * y, jet2 = (x, y) => [-x + c * y * y, y + 2 * c * x * y, -1, 2 * c * y, 1 + 2 * c * x];
  const s2 = M.saddleData({ U: U2, jet: jet2 }, [0, 0]), Rh = c * c / 1 + 2 * c * c / (1 * (1 + 2));
  report('R_z on a cubic saddle', Math.abs(s2.Rz - Rh) < 1e-6, 'R_z ' + s2.Rz.toFixed(8) + ', by hand ' + Rh.toFixed(8));
}

// 4. the network: weights sum to one, the weighted formula equals the recursion, the symmetric case
for (const g of [0, 0.4]) {
  const N = M.network(pots[g]), sM = N.wM[0] + N.wM[1], sE = N.wE.reduce((a, b) => a + b, 0);
  const formula = N.wM[0] * N.a1[0] + N.wM[1] * N.a1[1] - N.wE.reduce((a, w, e) => a + w * N.b1[e], 0);
  report('gamma=' + g + ': weights and first correction', Math.abs(sM - 1) < 1e-12 && Math.abs(sE - 1) < 1e-12 && Math.abs(formula - N.t1[0] / N.t0[0]) < 1e-12 && N.t0[0] > 0,
    'sum w_M ' + sM.toFixed(12) + ', sum w_E ' + sE.toFixed(12) + ', t1/t0 ' + (N.t1[0] / N.t0[0]).toFixed(6) + ' = ' + formula.toFixed(6) + ' | t0 ' + N.t0[0].toFixed(4) + ', t1 ' + N.t1[0].toFixed(4) + ', g ' + N.g0.map((v) => v.toFixed(4)) + ', M0 ' + N.M0.map((v) => v.toFixed(4)) + ', w_M ' + N.wM.map((v) => v.toFixed(4)) + ', w_E ' + N.wE.map((v) => v.toFixed(4)));
}
{
  const N0 = M.network(pots[0]), N4 = M.network(pots[0.4]);
  report('symmetric case: t0(u) = M0(u)/g, w_M = (2/3, 1/3)', Math.abs(N0.t0[0] - N0.M0[0] / N0.g0[0]) < 1e-12 && Math.abs(N0.wM[0] - 2 / 3) < 1e-12, 't0 ' + N0.t0[0].toFixed(6) + ', M0/g ' + (N0.M0[0] / N0.g0[0]).toFixed(6));
  console.log('INFO prose numbers: U(m_v) - h for gamma 0.4 = ' + (pots[0.4].U(...pots[0.4].mins[1]) - pots[0.4].h).toFixed(4) + '; t0(u) ' + N0.t0[0].toFixed(4) + ' -> ' + N4.t0[0].toFixed(4) + ' (ratio ' + (N4.t0[0] / N0.t0[0]).toFixed(4) + ')');
}

// 5. the lattice: reversibility, the solve, the embedded curve, the lattice against the continuum
{
  const P = pots[0.4], L = M.makeLattice(P, 0.24, M.DL), n = L.n; let rev = 0;
  for (let s = 0; s < L.N - n - 1; s++) { const pi = (t) => Math.exp(-(L.U[t] - L.U[0]) / 0.24); if ((s + 1) % n) rev = Math.max(rev, Math.abs(pi(s) * L.rE[s] / (pi(s + 1) * L.rW[s + 1]) - 1)); rev = Math.max(rev, Math.abs(pi(s) * L.rN[s] / (pi(s + n) * L.rS[s + n]) - 1)); }
  const [T] = M.latticeSolve(L, [new Float64Array(L.N).fill(1)]); let res = 0;
  for (let s = 0; s < L.N; s++) { if (L.lab[s] === 3) continue; const at = (t) => (L.lab[t] === 3 ? 0 : T[t]); let out = L.Q[s] * T[s]; if (L.rE[s]) out -= L.rE[s] * at(s + 1); if (L.rW[s]) out -= L.rW[s] * at(s - 1); if (L.rN[s]) out -= L.rN[s] * at(s + n); if (L.rS[s]) out -= L.rS[s] * at(s - n); res = Math.max(res, Math.abs(out - 1)); }
  report('lattice reversible for exp(-U/eps); solve residual', rev < 1e-12 && res < 1e-8, 'detailed balance ' + rev.toExponential(1) + ', max |(-L T)(x) - 1| ' + res.toExponential(1));
  const E = M.latticeExact(L), tot = E.share[0] + E.share[1] + E.share[2];
  report('cluster shares are below one in total', tot < 1 && tot > 0.95, 'u + v + D = ' + tot.toFixed(5));
  let cmax = 0;
  for (const g of [0, 0.4]) M.EPS_GRID.forEach((eps, i) => { const Lg = M.makeLattice(pots[g], eps, M.DL), v = M.latticeSolve(Lg, [new Float64Array(Lg.N).fill(1)])[0][Lg.start] * Math.exp(-M.DELTA / eps); cmax = Math.max(cmax, Math.abs(v - M.CURVE[String(g)][i])); });
  report('embedded curve equals a fresh computation', cmax < 2e-6, 'max difference ' + cmax.toExponential(1));
}
const rich = (P, eps, list = [0.05, 0.025, 0.0125]) => { const r = list.map((h) => { const L = M.makeLattice(P, eps, h); return M.latticeSolve(L, [new Float64Array(L.N).fill(1)])[0][L.start] * Math.exp(-M.DELTA / eps); }); return { r, c: (4 * r[2] - r[1]) / 3 }; };
{
  let worst = 0, line = '';
  for (const [g, eps] of [[0, 0.16], [0, 0.32], [0.4, 0.16], [0.4, 0.32]]) { const { r, c } = rich(pots[g], eps), e = Math.abs(r[0] / c - 1); worst = Math.max(worst, e); line += ' (' + g + ', ' + eps + ') ' + (100 * e).toFixed(3) + '%'; }
  report('lattice of spacing 0.05 against the continuum, eps >= 0.15 (measured)', worst < 0.0021, line);
  const { r, c } = rich(pots[0], 0.06), e6 = Math.abs(r[0] / c - 1);
  report('lattice against the continuum at eps = 0.06 (measured)', e6 < 0.0055, (100 * e6).toFixed(3) + '%');
}

// 6. the theorem's first correction: (T/e^{(H-h)/eps} - t0)/eps -> t1, on the continuum (Richardson in the spacing, 0.025 and 0.0125).
// Fit t1 + c2 eps + c3 eps^2 on eps in [0.05, 0.12], weighting each point by its lattice uncertainty |T(0.0125) - T(0.025)|/eps,
// which division by eps makes large at small eps, and compare the intercept with t1 within 3 standard errors.
// (Below eps = 0.05 the banded elimination loses accuracy: at 0.04 the two spacings disagree in the third digit.)
function wfit(pts) {   // pts: [eps, value, sigma]; returns [coefficients, standard errors]
  const n = 3, A = Array.from({ length: n }, () => Array(n).fill(0)), y = Array(n).fill(0);
  for (const [e, v, sg] of pts) { const f = [1, e, e * e], w = 1 / (sg * sg); for (let i = 0; i < n; i++) { y[i] += w * f[i] * v; for (let j = 0; j < n; j++) A[i][j] += w * f[i] * f[j]; } }
  const inv = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))), B = A.map((r) => r.slice());
  for (let k = 0; k < n; k++) { const pv = B[k][k]; for (let j = 0; j < n; j++) { B[k][j] /= pv; inv[k][j] /= pv; } for (let i = 0; i < n; i++) if (i !== k) { const m = B[i][k]; for (let j = 0; j < n; j++) { B[i][j] -= m * B[k][j]; inv[i][j] -= m * inv[k][j]; } } }
  const x = inv.map((r) => r.reduce((a, v, j) => a + v * y[j], 0));
  return [x, inv.map((r, i) => Math.sqrt(r[i]))];
}
for (const g of [0, 0.4]) {
  const N = M.network(pots[g]), pts = []; let line = '';
  for (const eps of [0.05, 0.06, 0.08, 0.1, 0.12]) {
    const { r, c } = rich(pots[g], eps, [0.05, 0.025, 0.0125]), sg = Math.abs(r[2] - r[1]) / eps;
    pts.push([eps, (c - N.t0[0]) / eps, sg]); line += ' ' + eps + ': ' + pts[pts.length - 1][1].toFixed(4) + '±' + sg.toFixed(4);
  }
  const [x, se] = wfit(pts), z = (x[0] - N.t1[0]) / se[0];
  // with the intercept fixed at t1: fit (value - t1)/eps = c2 + c3 eps and look at the normalized residuals
  let Sw = 0, Se = 0, Se2 = 0, Sy = 0, Sey = 0;
  for (const [e, v, sg] of pts) { const yv = (v - N.t1[0]) / e, w = (e / sg) ** 2; Sw += w; Se += w * e; Se2 += w * e * e; Sy += w * yv; Sey += w * e * yv; }
  const c3 = (Sw * Sey - Se * Sy) / (Sw * Se2 - Se * Se), c2 = (Sy - c3 * Se) / Sw;
  const res = Math.max(...pts.map(([e, v, sg]) => Math.abs(v - N.t1[0] - c2 * e - c3 * e * e) / sg));
  report('gamma=' + g + ': (T e^{-(H-h)/eps} - t0)/eps consistent with t1', Math.abs(z) < 3 && res < 3, line + ' | free fit intercept ' + x[0].toFixed(4) + ' ± ' + se[0].toFixed(4) + ' vs theorem t1 ' + N.t1[0].toFixed(4) + ' (z ' + z.toFixed(2) + '); intercept fixed at t1: max |residual|/sigma ' + res.toFixed(2));
}

// 6b. reaching the bottom of v before B: the solve is harmonic off A_v and B, and tends to the leading pass ratio g_uv/(g_uv + g_uD)
for (const g of [0, 0.4]) {
  const P = pots[g], N = M.network(P), L = M.makeLattice(P, 0.2, M.DL), h = M.enterV(L), n = L.n; let res = 0, rng = true;
  for (let s = 0; s < L.N; s++) {
    if (h[s] < -1e-12 || h[s] > 1 + 1e-12) rng = false;
    if (L.av[s] || L.lab[s] === 3) continue;
    const at = (t) => (L.lab[t] === 3 ? 0 : h[t]); let o = L.Q[s] * h[s];
    if (L.rE[s]) o -= L.rE[s] * at(s + 1); if (L.rW[s]) o -= L.rW[s] * at(s - 1); if (L.rN[s]) o -= L.rN[s] * at(s + n); if (L.rS[s]) o -= L.rS[s] * at(s - n);
    res = Math.max(res, Math.abs(o) / L.Q[s]);
  }
  const lead = N.g0[0] / (N.g0[0] + N.g0[2]), line = [0.12, 0.2, 0.24].map((e) => { const Le = M.makeLattice(P, e, M.DL); return e + ': ' + M.enterV(Le)[Le.start].toFixed(4); }).join(', ');
  const h12 = (() => { const Le = M.makeLattice(P, 0.12, M.DL); return M.enterV(Le)[Le.start]; })();
  report('gamma=' + g + ': reaching the bottom of v before B', res < 1e-9 && rng && Math.abs(h12 - lead) < 0.01, 'harmonic residual ' + res.toExponential(1) + ', values in [0, 1]: ' + rng + ' | exact ' + line + ' | leading g_uv/(g_uv+g_uD) ' + lead.toFixed(4));
}

// 7. the walk against the exact lattice values, within 3.5 standard errors (independent replicates)
const runWalk = (p, m, tracked) => { const W = M.makeWalk(m, p); if (tracked) W.track.fill(1); let S = 0.5; while (W.nAlive > 0) { M.advance(W, S, p, null, tracked ? () => {} : undefined); S *= 1.2; } return M.estimates(W); };
function check(name, gamma, eps, R, m, tracked) {
  const p = { gamma, eps }; p.set = M.setting(p);
  const reps = []; for (let r = 0; r < R; r++) reps.push(runWalk(p, m, tracked));
  const st = (f) => { const x = reps.map(f), me = x.reduce((a, b) => a + b, 0) / R; return [me, Math.sqrt(x.reduce((a, b) => a + (b - me) ** 2, 0) / (R - 1) / R)]; };
  const [mT, sT] = st((e) => e.T), [mu, su] = st((e) => e.share[0]), [mv, sv] = st((e) => e.share[1]), [mp, sp] = st((e) => e.pv);
  const z = [(mT - p.set.E.T) / sT, (mu - p.set.E.share[0]) / su, (mv - p.set.E.share[1]) / sv, (mp - p.set.E.pv) / sp];
  report(name, z.every((v) => Math.abs(v) < 3.5), 'T ' + mT.toFixed(2) + ' ± ' + sT.toFixed(2) + ' vs ' + p.set.E.T.toFixed(2) + ' | u ' + mu.toFixed(4) + ' ± ' + su.toFixed(4) + ' vs ' + p.set.E.share[0].toFixed(4) + ' | v ' + mv.toFixed(4) + ' ± ' + sv.toFixed(4) + ' vs ' + p.set.E.share[1].toFixed(4) + ' | bottom of v ' + mp.toFixed(4) + ' ± ' + sp.toFixed(4) + ' vs ' + p.set.E.pv.toFixed(4) + ' | z ' + z.map((v) => v.toFixed(2)).join(', '));
}
check('walk gamma=0 eps=0.24 (large run, 10 x 2000)', 0, 0.24, 10, 2000, false);
check('walk gamma=0.4 eps=0.24 (large run, 10 x 2000)', 0.4, 0.24, 10, 2000, false);
check('walk gamma=0 eps=0.32', 0, 0.32, 8, 1000, false);
check('walk gamma=0.4 eps=0.18', 0.4, 0.18, 6, 600, false);
check('walk with every walker tracked (trail callback on)', 0, 0.28, 6, 1000, true);
{ // the delta-method standard error of one run against the spread of replicates
  const p = { gamma: 0.4, eps: 0.26 }; p.set = M.setting(p);
  const reps = []; for (let r = 0; r < 16; r++) reps.push(runWalk(p, 1000));
  const x = reps.map((e) => e.share[1]), me = x.reduce((a, b) => a + b) / x.length, sd = Math.sqrt(x.reduce((a, b) => a + (b - me) ** 2, 0) / (x.length - 1)), se = reps.reduce((a, e) => a + e.seShare[1], 0) / reps.length;
  report('one-run standard error of a share matches the replicate spread', se / sd > 0.6 && se / sd < 1.6, 'mean SE ' + se.toFixed(5) + ', replicate SD ' + sd.toFixed(5));
}

// 8. the display schedule: frames for a run at speed 1 (assuming the walk keeps up), for the slider's ends
for (const eps of [0.16, 0.24, 0.32]) {
  const p = { gamma: 0, eps }; p.set = M.setting(p); const W = M.makeWalk(1000, p); let S = 0, fr = 0; const t0 = Date.now();
  while (W.nAlive > 0 && fr < 1e5) { M.advance(W, S, p); fr++; S += Math.max(0.02, 0.015 * S) * Math.min(400, (W.N / Math.max(1, W.nAlive)) ** 2); }
  const cpu = (Date.now() - t0) / 1000;
  report('run length eps=' + eps + ' (1,000 walkers)', fr / 60 > 3 && fr / 60 < 40 && cpu < 30, fr + ' frames = ' + (fr / 60).toFixed(1) + ' s at 60 fps; walk CPU ' + cpu.toFixed(1) + ' s in Node');
}
process.exit(ok ? 0 : 1);
