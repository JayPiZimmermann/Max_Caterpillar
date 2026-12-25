
(function(){
  'use strict';
  if (window.katex) {
    var origRender = window.katex.render;
    var origToStr = window.katex.renderToString;
    var baseMacros = { "\\MAX": "\\operatorname{MAX}" };
    window.katex.render = function(tex, el, opts) {
      opts = Object.assign({ output: 'html', macros: Object.assign({}, baseMacros) }, opts || {});
      return origRender.call(window.katex, tex, el, opts);
    };
    window.katex.renderToString = function(tex, opts) {
      opts = Object.assign({ output: 'html', macros: Object.assign({}, baseMacros) }, opts || {});
      return origToStr.call(window.katex, tex, opts);
    };
  }
})();

/* ==========================================================================
   Exact MAX with Two Hidden ReLU Layers — Pure Algebraic Exact-Rational Engine
   and Two-Mode Color-Grouped Interactive Unrolling Explorer
   ========================================================================== */

var MaxExpEngine = (function () {
  'use strict';

  /* ---- Exact BigInt Rational Arithmetic ---- */
  function bgcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b !== 0n) { var t = a % b; a = b; b = t; }
    return a;
  }
  function blcm(a, b) {
    if (a === 0n || b === 0n) return 0n;
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    return (a / bgcd(a, b)) * b;
  }
  function F(n, d) {
    n = BigInt(n);
    d = d === undefined ? 1n : BigInt(d);
    if (d === 0n) throw new Error('Division by zero');
    if (d < 0n) { n = -n; d = -d; }
    if (n === 0n) return { n: 0n, d: 1n };
    var g = bgcd(n, d);
    return { n: n / g, d: d / g };
  }
  var F0 = { n: 0n, d: 1n };
  var F1 = { n: 1n, d: 1n };
  function fAdd(a, b) { return F(a.n * b.d + b.n * a.d, a.d * b.d); }
  function fSub(a, b) { return F(a.n * b.d - b.n * a.d, a.d * b.d); }
  function fMul(a, b) { return F(a.n * b.n, a.d * b.d); }
  function fDiv(a, b) { return F(a.n * b.d, a.d * b.n); }
  function fNeg(a) { return { n: -a.n, d: a.d }; }
  function fIsZero(a) { return a.n === 0n; }
  function fNum(a) { return Number(a.n) / Number(a.d); }
  function fStr(a) { return a.d === 1n ? a.n.toString() : a.n.toString() + '/' + a.d.toString(); }
  function fTex(a, withPlus) {
    if (a.n === 0n) return '0';
    var sign = a.n < 0n ? '-' : (withPlus ? '+' : '');
    var an = a.n < 0n ? -a.n : a.n;
    if (a.d === 1n) return sign + an.toString();
    return sign + '\\tfrac{' + an.toString() + '}{' + a.d.toString() + '}';
  }
  function fCoefTex(a, isFirst) {
    var sign = a.n < 0n ? ' - ' : (isFirst ? '' : ' + ');
    var an = a.n < 0n ? -a.n : a.n;
    if (a.d === 1n) {
      return sign + (an === 1n ? '' : an.toString() + '\\,');
    }
    return sign + '\\tfrac{' + an.toString() + '}{' + a.d.toString() + '}\\,';
  }

  /* ---- Canonical S_N Functions h(x) = -sum_{a in L} x_a + sum k_v x_v - sum sigma(x_u - x_p) ---- */
  function pairIdx(N, i, j) {
    var idx = 0;
    for (var a = 1; a < i; a++) idx += (N - a);
    return idx + (j - i - 1);
  }

  function makeFnFromMarksEdges(N, L, marks, edges) {
    var xC = [];
    for (var i = 0; i <= N; i++) xC.push(F0);
    L.forEach(function (a) { xC[a] = fSub(xC[a], F1); });
    var mCopy = {};
    Object.keys(marks).forEach(function (k) {
      var v = +k, cnt = marks[v];
      if (cnt > 0) {
        mCopy[v] = cnt;
        xC[v] = fAdd(xC[v], F(cnt, 1));
      }
    });
    var numPairs = (N * (N - 1)) / 2;
    var pC = [];
    for (var p = 0; p < numPairs; p++) pC.push(F0);
    var eCopy = edges.map(function (e) { return [e[0], e[1]]; });
    eCopy.forEach(function (e) {
      var u = e[0], par = e[1];
      if (u < par) {
        var idx = pairIdx(N, u, par);
        pC[idx] = fSub(pC[idx], F1);
      } else {
        xC[u] = fSub(xC[u], F1);
        xC[par] = fAdd(xC[par], F1);
        var idx2 = pairIdx(N, par, u);
        pC[idx2] = fSub(pC[idx2], F1);
      }
    });
    var basisKey = xC.slice(1).map(fStr).join(',') + '|' + pC.map(fStr).join(',');
    return { N: N, L: L.slice(), marks: mCopy, edges: eCopy, xC: xC, pC: pC, basisKey: basisKey };
  }

  function makeInitFn(N, L) {
    return makeFnFromMarksEdges(N, L, {}, []);
  }
  function shiftFnPlusX(fn, i) {
    var m = Object.assign({}, fn.marks);
    m[i] = (m[i] || 0) + 1;
    return makeFnFromMarksEdges(fn.N, fn.L, m, fn.edges);
  }
  function shiftFnMinusPair(fn, u, par) {
    // t -> t - sigma(x_u - x_par)
    var e = fn.edges.concat([[u, par]]);
    return makeFnFromMarksEdges(fn.N, fn.L, fn.marks, e);
  }

  function evalForestFn(fn, x) {
    var val = 0;
    fn.L.forEach(function (a) { val -= x[a - 1]; });
    Object.keys(fn.marks).forEach(function (k) {
      var v = +k;
      val += fn.marks[v] * x[v - 1];
    });
    fn.edges.forEach(function (e) {
      var d = x[e[0] - 1] - x[e[1] - 1];
      if (d > 0) val -= d;
    });
    return val;
  }

  function evalSNBasis(N, xC, pC, x) {
    var val = 0;
    for (var i = 1; i <= N; i++) val += fNum(xC[i]) * x[i - 1];
    for (var a = 1; a <= N; a++) {
      for (var b = a + 1; b <= N; b++) {
        var c = fNum(pC[pairIdx(N, a, b)]);
        if (c !== 0) {
          var d = x[a - 1] - x[b - 1];
          if (d > 0) val += c * d;
        }
      }
    }
    return val;
  }

  function formatForestFnTex(fn) {
    var posParts = [];
    var vs = Object.keys(fn.marks).map(Number).sort(function (a, b) { return a - b; });
    vs.forEach(function (v) {
      var k = fn.marks[v];
      if (k > 0) posParts.push((k === 1 ? '' : k) + 'x_{' + v + '}');
    });
    var negL = fn.L.map(function (a) { return 'x_{' + a + '}'; }).join(' - ');
    var s = posParts.length > 0 ? (posParts.join(' + ') + ' - ' + negL) : ('-' + negL);
    fn.edges.forEach(function (e) {
      s += ' - \\sigma(x_{' + e[0] + '} - x_{' + e[1] + '})';
    });
    return s;
  }

  function formatSNBasisTex(N, xC, pC) {
    var terms = [];
    for (var i = 1; i <= N; i++) {
      if (!fIsZero(xC[i])) terms.push(fCoefTex(xC[i], terms.length === 0) + 'x_{' + i + '}');
    }
    for (var a = 1; a <= N; a++) {
      for (var b = a + 1; b <= N; b++) {
        var c = pC[pairIdx(N, a, b)];
        if (!fIsZero(c)) terms.push(fCoefTex(c, terms.length === 0) + '\\sigma(x_{' + a + '} - x_{' + b + '})');
      }
    }
    return terms.length ? terms.join('') : '0';
  }

  function addSNLinear(targetXC, targetPC, fn, scale) {
    for (var i = 1; i <= fn.N; i++) {
      if (!fIsZero(fn.xC[i])) targetXC[i] = fAdd(targetXC[i], fMul(scale, fn.xC[i]));
    }
    for (var p = 0; p < fn.pC.length; p++) {
      if (!fIsZero(fn.pC[p])) targetPC[p] = fAdd(targetPC[p], fMul(scale, fn.pC[p]));
    }
  }

  /* ---- Exact Analytic Solver for G_{S, r}(x, w) = t(x) (or sigma(t(x)) if r=0) ---- */
  function solveImplicitW(S, r, rhsVal, x) {
    var ys = S.map(function (i) { return x[i - 1]; }).sort(function (a, b) { return b - a; });
    var s = ys.length;
    if (r === 0) {
      if (s === 0) return 0;
      var target = rhsVal > 0 ? rhsVal : 0;
      if (target === 0) return ys[0];
      var pref0 = 0;
      for (var k0 = 1; k0 <= s; k0++) {
        pref0 += ys[k0 - 1];
        var w0 = (pref0 - target) / k0;
        var okHigh0 = ys[k0 - 1] >= w0 - 1e-12;
        var okLow0 = (k0 === s) || (w0 >= ys[k0] - 1e-12);
        if (okHigh0 && okLow0) return w0;
      }
      return (pref0 - target) / s;
    } else {
      var pref = 0;
      for (var k = 0; k <= s; k++) {
        if (k > 0) pref += ys[k - 1];
        var w = (pref - rhsVal) / (k + r);
        var okHigh = (k === 0) || (ys[k - 1] >= w - 1e-12);
        var okLow = (k === s) || (w >= ys[k] - 1e-12);
        if (okHigh && okLow) return w;
      }
      return -rhsVal / r;
    }
  }

  function trueSubsetAvgWL(N, L, x) {
    var inL = {};
    L.forEach(function (a) { inL[a] = true; });
    var opt = [];
    for (var i = 1; i <= N; i++) if (!inL[i]) opt.push(x[i - 1]);
    opt.sort(function (a, b) { return b - a; });
    var sum = 0;
    L.forEach(function (a) { sum += x[a - 1]; });
    var cnt = L.length;
    var best = sum / cnt;
    for (var j = 0; j < opt.length; j++) {
      sum += opt[j];
      cnt += 1;
      if (sum / cnt > best) best = sum / cnt;
    }
    return best;
  }

  /* ---- Contiguous-Slice Shift Space Enumerator D_r(M) & DP Tables (for Build Verification) ---- */
  function enumerateC0(slice) {
    if (slice.length === 0) return [];
    var out = [];
    for (var idx = 0; idx < slice.length; idx++) {
      var p = slice[idx];
      var lefts = enumerateA0(slice.slice(0, idx), p);
      var rights = enumerateA0(slice.slice(idx + 1), p);
      lefts.forEach(function (lf) {
        rights.forEach(function (rf) {
          out.push({ marks: Object.assign({}, lf.marks, rf.marks), edges: lf.edges.concat(rf.edges) });
        });
      });
    }
    return out;
  }
  function enumerateA0(slice, par) {
    if (slice.length === 0) return [{ marks: {}, edges: [] }];
    var out = [];
    for (var len = 1; len <= slice.length; len++) {
      var sub = slice.slice(0, len);
      var rest = enumerateA0(slice.slice(len), par);
      for (var idx = 0; idx < sub.length; idx++) {
        var p1 = sub[idx];
        var l1 = enumerateA0(sub.slice(0, idx), p1);
        var r1 = enumerateA0(sub.slice(idx + 1), p1);
        l1.forEach(function (lf) {
          r1.forEach(function (rf) {
            rest.forEach(function (tail) {
              out.push({
                marks: Object.assign({}, lf.marks, rf.marks, tail.marks),
                edges: lf.edges.concat(rf.edges, [[p1, par]], tail.edges)
              });
            });
          });
        });
      }
    }
    return out;
  }
  function enumerateCkWithPivot(slice, idx, r) {
    var p = slice[idx];
    var lefts = enumerateA0(slice.slice(0, idx), p);
    var rightSlice = slice.slice(idx + 1);
    var out = [];
    for (var k0 = 0; k0 <= r; k0++) {
      var rights = enumerateAk(rightSlice, p, r - k0);
      lefts.forEach(function (lf) {
        rights.forEach(function (rf) {
          var m = Object.assign({}, lf.marks, rf.marks);
          if (k0 > 0) m[p] = (m[p] || 0) + k0;
          out.push({ marks: m, edges: lf.edges.concat(rf.edges) });
        });
      });
    }
    return out;
  }
  function enumerateCk(slice, r) {
    if (slice.length === 0) return [];
    if (r === 0) return enumerateC0(slice);
    var out = [];
    for (var idx = 0; idx < slice.length; idx++) {
      out = out.concat(enumerateCkWithPivot(slice, idx, r));
    }
    return out;
  }
  function enumerateAk(slice, par, r) {
    if (slice.length === 0) return r === 0 ? [{ marks: {}, edges: [] }] : [];
    if (r === 0) return enumerateA0(slice, par);
    var out = [];
    for (var lastLen = 1; lastLen <= slice.length; lastLen++) {
      var pref = enumerateA0(slice.slice(0, slice.length - lastLen), par);
      var sufSlice = slice.slice(slice.length - lastLen);
      for (var idx = 0; idx < sufSlice.length; idx++) {
        var p2 = sufSlice[idx];
        var cks = enumerateCkWithPivot(sufSlice, idx, r);
        pref.forEach(function (pf) {
          cks.forEach(function (ck) {
            out.push({
              marks: Object.assign({}, pf.marks, ck.marks),
              edges: pf.edges.concat(ck.edges, [[p2, par]])
            });
          });
        });
      }
    }
    return out;
  }
  function enumerateSliceDr(N, L, slice, r) {
    function rec(sl, rem) {
      if (sl.length === 0) return rem === 0 ? [{ marks: {}, edges: [] }] : [];
      var out = [];
      for (var len = 1; len <= sl.length; len++) {
        for (var i = 0; i <= rem; i++) {
          var heads = enumerateCk(sl.slice(0, len), i);
          var tails = rec(sl.slice(len), rem - i);
          heads.forEach(function (h) {
            tails.forEach(function (tl) {
              var m = Object.assign({}, h.marks);
              Object.keys(tl.marks).forEach(function (k) { m[+k] = (m[+k] || 0) + tl.marks[k]; });
              out.push({ marks: m, edges: h.edges.concat(tl.edges) });
            });
          });
        }
      }
      return out;
    }
    return rec(slice, r).map(function (item) {
      return makeFnFromMarksEdges(N, L, item.marks, item.edges);
    });
  }

  function computeCountingTables(maxM, maxR) {
    var c0 = new Array(maxM + 1).fill(0);
    var a0 = new Array(maxM + 1).fill(0);
    a0[0] = 1;
    var m, p, r, i, j;
    for (m = 1; m <= maxM; m++) {
      for (p = 0; p < m; p++) c0[m] += a0[p] * a0[m - 1 - p];
      for (p = 1; p <= m; p++) a0[m] += c0[p] * a0[m - p];
    }
    var c = [], a = [], f = [];
    for (m = 0; m <= maxM; m++) {
      c.push(new Array(maxR + 1).fill(0));
      a.push(new Array(maxR + 1).fill(0));
      f.push(new Array(maxR + 1).fill(0));
    }
    a[0][0] = 1;
    f[0][0] = 1;
    for (m = 1; m <= maxM; m++) {
      for (r = 0; r <= maxR; r++) {
        for (p = 0; p < m; p++) {
          var sumA = 0;
          for (j = 0; j <= r; j++) sumA += a[m - 1 - p][j];
          c[m][r] += a0[p] * sumA;
        }
        for (p = 1; p <= m; p++) a[m][r] += c[p][r] * a0[m - p];
        for (p = 1; p <= m; p++) {
          for (i = 0; i <= r; i++) f[m][r] += c[p][i] * f[m - p][r - i];
        }
      }
    }
    return { c0: c0, a0: a0, c: c, a: a, f: f };
  }

  /* ---- Fast Memoized Summary Solver for Smart vs Arbitrary (No Add-Sub) Modes ---- */
  function solveSummary(N, L, mode) {
    // mode === 'smart' (adjacent Drop-S + last-index Drop-r) | 'arbitrary' (all-pair Drop-S + all-index Drop-r)
    var inL = {};
    L.forEach(function (a) { inL[a] = true; });
    var S0 = [];
    for (var i = 1; i <= N; i++) if (!inL[i]) S0.push(i);
    var r0 = L.length;
    var fn0 = makeInitFn(N, L);
    var numPairs = (N * (N - 1)) / 2;

    if (S0.length === 0) {
      var gXC0 = fn0.xC.map(function (v) { return fMul(v, F(-1, r0)); });
      var gPC0 = fn0.pC.map(function (v) { return fMul(v, F(-1, r0)); });
      return { N: N, L: L, S: S0, r0: r0, gXC: gXC0, gPC: gPC0, neurons: [], visitedWCount: 1 };
    }

    var visitedW = new Set();
    var memo = new Map();

    function makeEmptyRes() {
      var xC = []; for (var k = 0; k <= N; k++) xC.push(F0);
      var pC = []; for (var p = 0; p < numPairs; p++) pC.push(F0);
      return { xC: xC, pC: pC, neurons: new Map() };
    }
    function addRes(dst, src, scale) {
      if (fIsZero(scale)) return;
      for (var k = 1; k <= N; k++) {
        if (!fIsZero(src.xC[k])) dst.xC[k] = fAdd(dst.xC[k], fMul(scale, src.xC[k]));
      }
      for (var p = 0; p < numPairs; p++) {
        if (!fIsZero(src.pC[p])) dst.pC[p] = fAdd(dst.pC[p], fMul(scale, src.pC[p]));
      }
      src.neurons.forEach(function (entry, bk) {
        var nc = fAdd(dst.neurons.has(bk) ? dst.neurons.get(bk).coef : F0, fMul(scale, entry.coef));
        if (fIsZero(nc)) dst.neurons.delete(bk);
        else dst.neurons.set(bk, { fn: entry.fn, coef: nc });
      });
    }
    function addNeuron(dst, fn, scale) {
      if (fIsZero(scale)) return;
      var bk = fn.basisKey;
      var nc = fAdd(dst.neurons.has(bk) ? dst.neurons.get(bk).coef : F0, scale);
      if (fIsZero(nc)) dst.neurons.delete(bk);
      else dst.neurons.set(bk, { fn: fn, coef: nc });
    }
    function remAt(arr, idx) {
      var c = arr.slice();
      c.splice(idx, 1);
      return c;
    }

    function solveW(S, r, fn) {
      var wId = S.join(',') + '|' + r + '|' + fn.basisKey;
      visitedW.add(wId);
      if (S.length === 0) {
        var base = makeEmptyRes();
        addSNLinear(base.xC, base.pC, fn, F(-1, r));
        return base;
      }
      var mKey = 'W|' + wId;
      if (memo.has(mKey)) return memo.get(mKey);
      var out = makeEmptyRes();
      var s = S.length;
      var inv = F(1, s + r);
      addSNLinear(out.xC, out.pC, fn, fNeg(inv));

      if (mode === 'smart') {
        var iLast = S[s - 1];
        var cMark = F(s, s + r);
        addRes(out, solveE(S, r - 1, s - 1, shiftFnPlusX(fn, iLast)), cMark);
        addRes(out, solveW(remAt(S, s - 1), r, fn), cMark);
        for (var b = 0; b < s - 1; b++) {
          var cb = F(b + 1, s + r);
          addRes(out, solveE(remAt(S, b + 1), r, b, shiftFnMinusPair(fn, S[b + 1], S[b])), cb);
          addRes(out, solveE(remAt(S, b), r, b, shiftFnMinusPair(fn, S[b], S[b + 1])), fNeg(cb));
        }
      } else {
        for (var a = 0; a < s; a++) {
          addRes(out, solveE(S, r - 1, a, shiftFnPlusX(fn, S[a])), inv);
          addRes(out, solveW(remAt(S, a), r, fn), inv);
        }
      }
      memo.set(mKey, out);
      return out;
    }

    function solveE(S, r, slotV, fn) {
      var wId = S.join(',') + '|' + r + '|' + fn.basisKey;
      visitedW.add(wId);
      var mKey = 'E|' + slotV + '|' + wId;
      if (memo.has(mKey)) return memo.get(mKey);
      var out = makeEmptyRes();
      var s = S.length;
      if (s === 1 && r === 0) {
        addNeuron(out, fn, F1);
        memo.set(mKey, out);
        return out;
      }
      var inv = F(1, s + r);
      if (r === 0) addNeuron(out, fn, inv);
      else addSNLinear(out.xC, out.pC, fn, inv);

      if (mode === 'smart') {
        if (r >= 1) {
          var rScale = F(r, s + r);
          addRes(out, solveE(S, r - 1, s - 1, shiftFnPlusX(fn, S[s - 1])), rScale);
          addRes(out, solveW(remAt(S, s - 1), r, fn), rScale);
        }
        var a1 = slotV + 1;
        for (var b = 0; b < s - 1; b++) {
          var b1 = b + 1;
          var numB = (b1 >= a1 ? (s + r) : 0) - b1;
          var cb = F(numB, s + r);
          addRes(out, solveE(remAt(S, b + 1), r, b, shiftFnMinusPair(fn, S[b + 1], S[b])), cb);
          addRes(out, solveE(remAt(S, b), r, b, shiftFnMinusPair(fn, S[b], S[b + 1])), fNeg(cb));
        }
      } else {
        var vCoord = S[slotV];
        if (r >= 1) {
          var rSc = F(r, s + r);
          addRes(out, solveE(S, r - 1, slotV, shiftFnPlusX(fn, vCoord)), rSc);
          addRes(out, solveW(remAt(S, slotV), r, fn), rSc);
        }
        for (var idxI = 0; idxI < s; idxI++) {
          if (idxI === slotV) continue;
          var iCoord = S[idxI];
          // -(1/(s+r)) * [ sigma(x_i - w_{S\{v}, r, t - sigma(x_v - x_i)}) - sigma(x_v - w_{S\{i}, r, t - sigma(x_i - x_v)}) ]
          var sDropV = remAt(S, slotV);
          var newSlotI = idxI < slotV ? idxI : idxI - 1;
          var sDropI = remAt(S, idxI);
          var newSlotV = slotV < idxI ? slotV : slotV - 1;
          addRes(out, solveE(sDropV, r, newSlotI, shiftFnMinusPair(fn, vCoord, iCoord)), fNeg(inv));
          addRes(out, solveE(sDropI, r, newSlotV, shiftFnMinusPair(fn, iCoord, vCoord)), inv);
        }
      }
      memo.set(mKey, out);
      return out;
    }

    var ans = solveW(S0, r0, fn0);
    var nArr = [];
    ans.neurons.forEach(function (v) { if (!fIsZero(v.coef)) nArr.push(v); });
    return {
      N: N, L: L, S: S0, r0: r0,
      gXC: ans.xC, gPC: ans.pC,
      neurons: nArr,
      visitedWCount: visitedW.size
    };
  }

  /* ========================================================================
     1. SMART UNROLLING ENGINE (Color-Grouped by w_k, Per-Color Sub / Add-Sub / Drop)
     ======================================================================== */
  function createSmartUnroller(N, L) {
    var inL = {};
    L.forEach(function (a) { inL[a] = true; });
    var S0 = [];
    for (var i = 1; i <= N; i++) if (!inL[i]) S0.push(i);
    var r0 = L.length;
    var numPairs = (N * (N - 1)) / 2;
    var fn0 = makeInitFn(N, L);

    var xC, pC, neurons, groups, wRegistry, nextWId, stepsCount, lastAction, undoStack;

    function makeWKey(S, r, fn) {
      return S.join(',') + '|' + r + '|' + fn.basisKey;
    }

    function registerW(S, r, fn) {
      var wk = makeWKey(S, r, fn);
      if (!wRegistry.has(wk)) {
        var id = nextWId++;
        wRegistry.set(wk, {
          wKey: wk,
          id: id,
          sym: 'w_{' + id + '}',
          colorIdx: (id - 1),
          S: S.slice(),
          r: r,
          d: S.length + r,
          fn: fn
        });
      }
      return wRegistry.get(wk);
    }

    function makeEmptyGroup(meta) {
      var s = meta.S.length;
      var cE = [];
      var cDelta = [];
      var cDiff = [];
      for (var a = 0; a < s; a++) {
        cE.push(F0);
        cDelta.push(F0);
        var row = [];
        for (var c = 0; c < s; c++) row.push(F0);
        cDiff.push(row);
      }
      return {
        wKey: meta.wKey,
        meta: meta,
        cW: F0,
        cE: cE,
        cDelta: cDelta,
        cDiff: cDiff,
        fresh: false
      };
    }

    function cloneGroup(G) {
      return {
        wKey: G.wKey,
        meta: G.meta,
        cW: G.cW,
        cE: G.cE.slice(),
        cDelta: G.cDelta.slice(),
        cDiff: G.cDiff.map(function (row) { return row.slice(); }),
        fresh: G.fresh
      };
    }

    function isGroupZero(G) {
      if (!fIsZero(G.cW)) return false;
      var s = G.meta.S.length;
      for (var a = 0; a < s; a++) {
        if (!fIsZero(G.cE[a]) || !fIsZero(G.cDelta[a])) return false;
        for (var c = a + 1; c < s; c++) {
          if (!fIsZero(G.cDiff[a][c])) return false;
        }
      }
      return true;
    }

    function getGroupPhase(G) {
      // 'Sub' if any raw W or E_v present;
      // else 'Add_Sub' if any non-last Delta_a (a < s-1) or non-adjacent Diff_{a,c} (c > a+1) present;
      // else 'Drop'
      if (!fIsZero(G.cW)) return 'Sub';
      var s = G.meta.S.length;
      var a, c;
      for (a = 0; a < s; a++) {
        if (!fIsZero(G.cE[a])) return 'Sub';
      }
      for (a = 0; a < s - 1; a++) {
        if (!fIsZero(G.cDelta[a])) return 'Add_Sub';
      }
      for (a = 0; a < s; a++) {
        for (c = a + 2; c < s; c++) {
          if (!fIsZero(G.cDiff[a][c])) return 'Add_Sub';
        }
      }
      return 'Drop';
    }

    function ensureGroup(S, r, fn) {
      var meta = registerW(S, r, fn);
      if (!groups.has(meta.wKey)) {
        groups.set(meta.wKey, makeEmptyGroup(meta));
      }
      return groups.get(meta.wKey);
    }

    function pruneGroup(wk) {
      var G = groups.get(wk);
      if (G && isGroupZero(G)) groups.delete(wk);
    }

    function addNeuron(fn, scale) {
      if (fIsZero(scale)) return;
      var bk = fn.basisKey;
      if (neurons.has(bk)) {
        var ex = neurons.get(bk);
        var nc = fAdd(ex.coef, scale);
        if (fIsZero(nc)) neurons.delete(bk);
        else ex.coef = nc;
      } else {
        neurons.set(bk, { fn: fn, coef: scale });
      }
    }

    function cloneSnap() {
      var nCopy = new Map();
      neurons.forEach(function (v, k) { nCopy.set(k, { fn: v.fn, coef: v.coef }); });
      var gCopy = new Map();
      groups.forEach(function (v, k) { gCopy.set(k, cloneGroup(v)); });
      var regCopy = new Map();
      wRegistry.forEach(function (v, k) { regCopy.set(k, v); });
      return {
        xC: xC.slice(),
        pC: pC.slice(),
        neurons: nCopy,
        groups: gCopy,
        wRegistry: regCopy,
        nextWId: nextWId,
        stepsCount: stepsCount,
        lastAction: lastAction
      };
    }

    function restoreSnap(sn) {
      xC = sn.xC;
      pC = sn.pC;
      neurons = sn.neurons;
      groups = sn.groups;
      wRegistry = sn.wRegistry;
      nextWId = sn.nextWId;
      stepsCount = sn.stepsCount;
      lastAction = sn.lastAction;
    }

    function reset() {
      xC = []; for (var i = 0; i <= N; i++) xC.push(F0);
      pC = []; for (var p = 0; p < numPairs; p++) pC.push(F0);
      addSNLinear(xC, pC, fn0, fNeg(F1)); // -(-sum_{a in L} x_a) = +sum_{a in L} x_a
      neurons = new Map();
      groups = new Map();
      wRegistry = new Map();
      nextWId = 1;
      stepsCount = 0;
      lastAction = null;
      undoStack = [];

      if (S0.length > 0) {
        var G1 = ensureGroup(S0, r0, fn0);
        for (var a = 0; a < S0.length; a++) {
          G1.cDelta[a] = F1;
        }
      }
    }

    function clearFreshFlags() {
      groups.forEach(function (G) { G.fresh = false; });
    }

    function applyGroupSubNoSnap(wk) {
      var G = groups.get(wk);
      if (!G || getGroupPhase(G) !== 'Sub') return false;
      var S = G.meta.S, r = G.meta.r, fn = G.meta.fn;
      var s = S.length;
      var inv = F(1, s + r);
      var a, c;

      // 1) Sub-w on G.cW (when r >= 1)
      if (!fIsZero(G.cW)) {
        var cw = G.cW;
        G.cW = F0;
        if (s === 0) {
          addSNLinear(xC, pC, fn, fMul(cw, F(-1, r)));
        } else {
          addSNLinear(xC, pC, fn, fMul(cw, fNeg(inv)));
          var dScale = fMul(cw, inv);
          for (a = 0; a < s; a++) {
            G.cDelta[a] = fAdd(G.cDelta[a], dScale);
          }
        }
      }

      // 2) Sub-sigma on every G.cE[a]
      for (a = 0; a < s; a++) {
        var ce = G.cE[a];
        if (fIsZero(ce)) continue;
        G.cE[a] = F0;
        if (s === 1 && r === 0) {
          addNeuron(fn, ce);
        } else {
          if (r === 0) {
            addNeuron(fn, fMul(ce, inv));
          } else {
            addSNLinear(xC, pC, fn, fMul(ce, inv));
            G.cDelta[a] = fAdd(G.cDelta[a], fMul(ce, F(r, s + r)));
          }
          var diffScale = fMul(ce, inv);
          for (c = 0; c < s; c++) {
            if (c < a) {
              // - (sigma(x_c - w) - sigma(x_a - w))
              G.cDiff[c][a] = fSub(G.cDiff[c][a], diffScale);
            } else if (c > a) {
              // - (sigma(x_c - w) - sigma(x_a - w)) = + (sigma(x_a - w) - sigma(x_c - w))
              G.cDiff[a][c] = fAdd(G.cDiff[a][c], diffScale);
            }
          }
        }
      }

      G.fresh = true;
      pruneGroup(wk);
      stepsCount += 1;
      lastAction = { kind: 'Sub', meta: G.meta };
      return true;
    }

    function applyGroupAddSubNoSnap(wk) {
      var G = groups.get(wk);
      if (!G || getGroupPhase(G) !== 'Add_Sub') return false;
      var s = G.meta.S.length;
      var a, b, c;

      // Telescope non-last cDelta[a] (a < s - 1) into cDelta[s - 1] + sum_{b=a}^{s-2} Diff_{b, b+1}
      for (a = 0; a < s - 1; a++) {
        var cd = G.cDelta[a];
        if (fIsZero(cd)) continue;
        G.cDelta[a] = F0;
        G.cDelta[s - 1] = fAdd(G.cDelta[s - 1], cd);
        for (b = a; b < s - 1; b++) {
          G.cDiff[b][b + 1] = fAdd(G.cDiff[b][b + 1], cd);
        }
      }

      // Telescope non-adjacent cDiff[a][c] (c > a + 1) into sum_{b=a}^{c-1} Diff_{b, b+1}
      for (a = 0; a < s; a++) {
        for (c = a + 2; c < s; c++) {
          var cf = G.cDiff[a][c];
          if (fIsZero(cf)) continue;
          G.cDiff[a][c] = F0;
          for (b = a; b < c; b++) {
            G.cDiff[b][b + 1] = fAdd(G.cDiff[b][b + 1], cf);
          }
        }
      }

      G.fresh = true;
      pruneGroup(wk);
      stepsCount += 1;
      lastAction = { kind: 'Add_Sub', meta: G.meta };
      return true;
    }

    function remAt(arr, idx) {
      var out = arr.slice();
      out.splice(idx, 1);
      return out;
    }

    function applyGroupDropNoSnap(wk) {
      var G = groups.get(wk);
      if (!G || getGroupPhase(G) !== 'Drop') return false;
      var S = G.meta.S, r = G.meta.r, fn = G.meta.fn;
      var s = S.length;
      groups.delete(wk);

      // 1) Adjacent Drop-S on (i_b, i_{b+1}) for 0 <= b < s - 1
      for (var b = 0; b < s - 1; b++) {
        var cf = G.cDiff[b][b + 1];
        if (fIsZero(cf)) continue;
        var sLeft = remAt(S, b + 1);
        var fnLeft = shiftFnMinusPair(fn, S[b + 1], S[b]);
        var gLeft = ensureGroup(sLeft, r, fnLeft);
        gLeft.cE[b] = fAdd(gLeft.cE[b], cf);
        gLeft.fresh = true;
        pruneGroup(gLeft.wKey);

        var sRight = remAt(S, b);
        var fnRight = shiftFnMinusPair(fn, S[b], S[b + 1]);
        var gRight = ensureGroup(sRight, r, fnRight);
        gRight.cE[b] = fSub(gRight.cE[b], cf);
        gRight.fresh = true;
        pruneGroup(gRight.wKey);
      }

      // 2) Last-index Drop-r on i_{s-1}
      if (s >= 1 && !fIsZero(G.cDelta[s - 1])) {
        var cd = G.cDelta[s - 1];
        var iLast = S[s - 1];
        var fnPlus = shiftFnPlusX(fn, iLast);
        var gPlus = ensureGroup(S, r - 1, fnPlus);
        gPlus.cE[s - 1] = fAdd(gPlus.cE[s - 1], cd);
        gPlus.fresh = true;
        pruneGroup(gPlus.wKey);

        var sMinus = remAt(S, s - 1);
        var gMinus = ensureGroup(sMinus, r, fn);
        gMinus.cW = fAdd(gMinus.cW, cd);
        gMinus.fresh = true;
        pruneGroup(gMinus.wKey);
      }

      stepsCount += 1;
      lastAction = { kind: 'Drop', meta: G.meta };
      return true;
    }

    function actOnGroup(wk) {
      var G = groups.get(wk);
      if (!G) return false;
      var snap = cloneSnap();
      clearFreshFlags();
      var ph = getGroupPhase(G);
      var ok = false;
      if (ph === 'Sub') ok = applyGroupSubNoSnap(wk);
      else if (ph === 'Add_Sub') ok = applyGroupAddSubNoSnap(wk);
      else ok = applyGroupDropNoSnap(wk);
      if (!ok) return false;
      undoStack.push(snap);
      return true;
    }

    function applyPhaseWave(targetPhase) {
      var keys = [];
      groups.forEach(function (G, wk) {
        if (getGroupPhase(G) === targetPhase) keys.push(wk);
      });
      if (!keys.length) return false;
      var snap = cloneSnap();
      clearFreshFlags();
      keys.forEach(function (wk) {
        if (targetPhase === 'Sub') applyGroupSubNoSnap(wk);
        else if (targetPhase === 'Add_Sub') applyGroupAddSubNoSnap(wk);
        else applyGroupDropNoSnap(wk);
      });
      lastAction = { kind: 'Wave_' + targetPhase, count: keys.length };
      undoStack.push(snap);
      return true;
    }

    function pickNextGroupKey() {
      // Highest size d first, then Sub -> Add_Sub -> Drop, then lowest id
      var best = null;
      var bestScore = -1;
      var phaseScore = { 'Sub': 3, 'Add_Sub': 2, 'Drop': 1 };
      groups.forEach(function (G, wk) {
        var ph = getGroupPhase(G);
        var sc = G.meta.d * 10 + phaseScore[ph];
        if (sc > bestScore) { bestScore = sc; best = wk; }
      });
      return best;
    }

    function stepOne() {
      var wk = pickNextGroupKey();
      return wk ? actOnGroup(wk) : false;
    }

    function unrollAll() {
      if (groups.size === 0) return false;
      var snap = cloneSnap();
      clearFreshFlags();
      var guard = 0;
      while (groups.size > 0) {
        var wk = pickNextGroupKey();
        if (!wk) break;
        var ph = getGroupPhase(groups.get(wk));
        if (ph === 'Sub') applyGroupSubNoSnap(wk);
        else if (ph === 'Add_Sub') applyGroupAddSubNoSnap(wk);
        else applyGroupDropNoSnap(wk);
        guard++;
        if (guard > 20000) throw new Error('Smart unrollAll exceeded 20000 group operations');
      }
      lastAction = { kind: 'UnrollAll' };
      undoStack.push(snap);
      return true;
    }

    function undo() {
      if (!undoStack.length) return false;
      restoreSnap(undoStack.pop());
      return true;
    }

    function evalCurrentRHS(x) {
      var val = evalSNBasis(N, xC, pC, x);
      neurons.forEach(function (entry) {
        var h = evalForestFn(entry.fn, x);
        if (h > 0) val += fNum(entry.coef) * h;
      });
      groups.forEach(function (G) {
        var S = G.meta.S, r = G.meta.r, fn = G.meta.fn;
        var s = S.length;
        var tVal = evalForestFn(fn, x);
        var wVal = solveImplicitW(S, r, tVal, x);
        if (!fIsZero(G.cW)) val += fNum(G.cW) * wVal;
        var sigs = S.map(function (coord) {
          var u = x[coord - 1] - wVal;
          return u > 0 ? u : 0;
        });
        for (var a = 0; a < s; a++) {
          if (!fIsZero(G.cE[a])) val += fNum(G.cE[a]) * sigs[a];
          if (!fIsZero(G.cDelta[a])) val += fNum(G.cDelta[a]) * (sigs[a] + wVal);
          for (var c = a + 1; c < s; c++) {
            if (!fIsZero(G.cDiff[a][c])) val += fNum(G.cDiff[a][c]) * (sigs[a] - sigs[c]);
          }
        }
      });
      return val;
    }

    function getState() {
      var groupList = [];
      var countsByPhase = { 'Sub': 0, 'Add_Sub': 0, 'Drop': 0 };
      groups.forEach(function (G) {
        var ph = getGroupPhase(G);
        countsByPhase[ph] += 1;
        groupList.push({ group: G, phase: ph });
      });
      groupList.sort(function (a, b) {
        if (b.group.meta.d !== a.group.meta.d) return b.group.meta.d - a.group.meta.d;
        return a.group.meta.id - b.group.meta.id;
      });
      return {
        mode: 'smart',
        N: N, L: L, S: S0, r0: r0, fn0: fn0,
        xC: xC, pC: pC, neurons: neurons,
        groupList: groupList,
        countsByPhase: countsByPhase,
        visitedWCount: wRegistry.size,
        stepsCount: stepsCount,
        lastAction: lastAction,
        canUndo: undoStack.length > 0
      };
    }

    reset();
    return {
      reset: reset,
      actOnGroup: actOnGroup,
      applyPhaseWave: applyPhaseWave,
      getGroupPhase: getGroupPhase,
      stepOne: stepOne,
      unrollAll: unrollAll,
      undo: undo,
      evalCurrentRHS: evalCurrentRHS,
      getState: getState
    };
  }

  /* ========================================================================
     2. ARBITRARY UNROLLING ENGINE (No Add-Sub — Individual Clickable Boxes!)
     ======================================================================== */
  function createArbitraryUnroller(N, L) {
    var inL = {};
    L.forEach(function (a) { inL[a] = true; });
    var S0 = [];
    for (var i = 1; i <= N; i++) if (!inL[i]) S0.push(i);
    var r0 = L.length;
    var numPairs = (N * (N - 1)) / 2;
    var fn0 = makeInitFn(N, L);

    var xC, pC, neurons, frontier, wRegistry, nextWId, stepsCount, lastAction, undoStack;

    function registerW(S, r, fn) {
      var wk = S.join(',') + '|' + r + '|' + fn.basisKey;
      if (!wRegistry.has(wk)) {
        var id = nextWId++;
        wRegistry.set(wk, {
          wKey: wk,
          id: id,
          sym: 'w_{' + id + '}',
          colorIdx: (id - 1),
          S: S.slice(),
          r: r,
          d: S.length + r,
          fn: fn
        });
      }
      return wRegistry.get(wk);
    }

    function remAt(arr, idx) {
      var out = arr.slice();
      out.splice(idx, 1);
      return out;
    }

    function makeArbBoxSigned(type, slotA, slotC, S, r, fn, routed) {
      var sign = F1;
      if (type === 'Diff' && slotA > slotC) {
        var tmp = slotA; slotA = slotC; slotC = tmp;
        sign = fNeg(F1);
      }
      var meta = registerW(S, r, fn);
      var rule = type === 'W' ? 'Sub_w' : (type === 'E' ? 'Sub_sig' : (type === 'Delta' ? 'Drop_r' : 'Drop_S'));
      var subRank = (type === 'W' || type === 'E') ? 3 : (routed ? 1 : 2);
      var rank = meta.d * 6 + subRank;
      var key = type + '|' + slotA + '|' + slotC + '|' + (routed ? '1' : '0') + '|' + meta.wKey;
      return {
        box: {
          key: key,
          type: type,
          slotA: slotA,
          slotC: slotC,
          meta: meta,
          d: meta.d,
          routed: !!routed,
          rank: rank,
          rule: rule
        },
        sign: sign
      };
    }
    function makeArbBox(type, slotA, slotC, S, r, fn) {
      return makeArbBoxSigned(type, slotA, slotC, S, r, fn, false).box;
    }

    function expandArbBox(B, pivotSlot) {
      var S = B.meta.S, r = B.meta.r, fn = B.meta.fn;
      var s = S.length;
      var inv = F(1, s + r);
      var children = [];
      var snScale = F0;
      var neuronScale = F0;
      var a;

      function pushChild(bSigned, factor) {
        children.push({ box: bSigned.box, factor: fMul(factor, bSigned.sign) });
      }

      if (B.type === 'W') {
        if (s === 0) {
          snScale = F(-1, r);
        } else {
          snScale = fNeg(inv);
          for (a = 0; a < s; a++) {
            pushChild(makeArbBoxSigned('Delta', a, -1, S, r, fn, false), inv);
          }
        }
      } else if (B.type === 'E') {
        var v = B.slotA;
        if (s === 1 && r === 0) {
          neuronScale = F1;
        } else {
          if (r === 0) neuronScale = inv;
          else {
            snScale = inv;
            pushChild(makeArbBoxSigned('Delta', v, -1, S, r, fn, false), F(r, s + r));
          }
          for (a = 0; a < s; a++) {
            if (a === v) continue;
            pushChild(makeArbBoxSigned('Diff', a, v, S, r, fn, false), fNeg(inv));
          }
        }
      } else if (B.type === 'Delta') {
        if (pivotSlot !== undefined && pivotSlot >= 0 && pivotSlot !== B.slotA) {
          // Random Add-Sub pivot through S[pivotSlot]!
          pushChild(makeArbBoxSigned('Diff', B.slotA, pivotSlot, S, r, fn, true), F1);
          pushChild(makeArbBoxSigned('Delta', pivotSlot, -1, S, r, fn, true), F1);
        } else {
          var idx = B.slotA;
          var coord = S[idx];
          pushChild(makeArbBoxSigned('E', idx, -1, S, r - 1, shiftFnPlusX(fn, coord), false), F1);
          pushChild(makeArbBoxSigned('W', 0, -1, remAt(S, idx), r, fn, false), F1);
        }
      } else if (B.type === 'Diff') {
        if (pivotSlot !== undefined && pivotSlot >= 0 && pivotSlot !== B.slotA && pivotSlot !== B.slotC) {
          // Random Add-Sub pivot through S[pivotSlot]!
          pushChild(makeArbBoxSigned('Diff', B.slotA, pivotSlot, S, r, fn, true), F1);
          pushChild(makeArbBoxSigned('Diff', pivotSlot, B.slotC, S, r, fn, true), F1);
        } else {
          var ia = B.slotA, ic = B.slotC;
          var ca = S[ia], cc = S[ic];
          pushChild(makeArbBoxSigned('E', ia, -1, remAt(S, ic), r, shiftFnMinusPair(fn, cc, ca), false), F1);
          pushChild(makeArbBoxSigned('E', ic - 1, -1, remAt(S, ia), r, shiftFnMinusPair(fn, ca, cc), false), fNeg(F1));
        }
      }
      return { snScale: snScale, neuronScale: neuronScale, children: children, pivotSlot: pivotSlot };
    }

    function evalArbBox(B, x) {
      var S = B.meta.S, r = B.meta.r, fn = B.meta.fn;
      var tVal = evalForestFn(fn, x);
      var wVal = solveImplicitW(S, r, tVal, x);
      if (B.type === 'W') return wVal;
      var uA = x[S[B.slotA] - 1] - wVal;
      var rA = uA > 0 ? uA : 0;
      if (B.type === 'E') return rA;
      if (B.type === 'Delta') return rA + wVal;
      var uC = x[S[B.slotC] - 1] - wVal;
      var rC = uC > 0 ? uC : 0;
      return rA - rC;
    }

    function cloneSnap() {
      var nCopy = new Map();
      neurons.forEach(function (v, k) { nCopy.set(k, { fn: v.fn, coef: v.coef }); });
      var fCopy = frontier.map(function (it) { return { box: it.box, coef: it.coef, fresh: it.fresh }; });
      var regCopy = new Map();
      wRegistry.forEach(function (v, k) { regCopy.set(k, v); });
      return {
        xC: xC.slice(), pC: pC.slice(), neurons: nCopy, frontier: fCopy,
        wRegistry: regCopy, nextWId: nextWId, stepsCount: stepsCount, lastAction: lastAction
      };
    }

    function restoreSnap(sn) {
      xC = sn.xC; pC = sn.pC; neurons = sn.neurons; frontier = sn.frontier;
      wRegistry = sn.wRegistry; nextWId = sn.nextWId; stepsCount = sn.stepsCount; lastAction = sn.lastAction;
    }

    function reset() {
      xC = []; for (var i = 0; i <= N; i++) xC.push(F0);
      pC = []; for (var p = 0; p < numPairs; p++) pC.push(F0);
      addSNLinear(xC, pC, fn0, fNeg(F1));
      neurons = new Map();
      frontier = [];
      wRegistry = new Map();
      nextWId = 1;
      stepsCount = 0;
      lastAction = null;
      undoStack = [];
      registerW(S0, r0, fn0);
      for (var a = 0; a < S0.length; a++) {
        frontier.push({ box: makeArbBox('Delta', a, -1, S0, r0, fn0), coef: F1, fresh: false });
      }
    }

    function applyOneBoxNoSnap(key, pivotSlot, skipFreshClear) {
      var idx = -1;
      for (var i = 0; i < frontier.length; i++) {
        if (frontier[i].box.key === key) { idx = i; break; }
      }
      if (idx === -1) return false;
      if (!skipFreshClear) frontier.forEach(function (it) { it.fresh = false; });
      var picked = frontier[idx];
      var B = picked.box, c = picked.coef;
      frontier.splice(idx, 1);

      var exp = expandArbBox(B, pivotSlot);
      if (!fIsZero(exp.snScale)) {
        addSNLinear(xC, pC, B.meta.fn, fMul(c, exp.snScale));
      }
      if (!fIsZero(exp.neuronScale)) {
        var nContrib = fMul(c, exp.neuronScale);
        var bk = B.meta.fn.basisKey;
        if (neurons.has(bk)) {
          var ex = neurons.get(bk);
          var nc = fAdd(ex.coef, nContrib);
          if (fIsZero(nc)) neurons.delete(bk);
          else ex.coef = nc;
        } else {
          neurons.set(bk, { fn: B.meta.fn, coef: nContrib });
        }
      }

      var insertPos = idx;
      exp.children.forEach(function (ch) {
        var contrib = fMul(c, ch.factor);
        if (fIsZero(contrib)) return;
        var cb = ch.box;
        var found = -1;
        for (var j = 0; j < frontier.length; j++) {
          if (frontier[j].box.key === cb.key) { found = j; break; }
        }
        if (found !== -1) {
          var sumC = fAdd(frontier[found].coef, contrib);
          if (fIsZero(sumC)) {
            frontier.splice(found, 1);
            if (found < insertPos) insertPos--;
          } else {
            frontier[found].coef = sumC;
            if (!skipFreshClear) frontier[found].fresh = true;
          }
        } else {
          frontier.splice(insertPos, 0, { box: cb, coef: contrib, fresh: !skipFreshClear });
          insertPos++;
        }
      });

      stepsCount += 1;
      lastAction = { box: B, exp: exp };
      return true;
    }

    function clickBox(key) {
      var snap = cloneSnap();
      if (!applyOneBoxNoSnap(key, undefined, false)) return false;
      undoStack.push(snap);
      return true;
    }

    function chooseRandomBoxAndPivot(rngFn) {
      var rnd = rngFn || Math.random;
      var maxD = 0;
      var i;
      for (i = 0; i < frontier.length; i++) {
        if (frontier[i].box.d > maxD) maxD = frontier[i].box.d;
      }
      var cands = [];
      for (i = 0; i < frontier.length; i++) {
        if (frontier[i].box.d === maxD) cands.push(frontier[i].box);
      }
      var B = cands[Math.floor(rnd() * cands.length)];
      var pivot = undefined;
      var s = B.meta.S.length;
      if (!B.routed && B.type === 'Delta' && s >= 2 && rnd() < 0.55) {
        var o1 = [];
        for (i = 0; i < s; i++) if (i !== B.slotA) o1.push(i);
        pivot = o1[Math.floor(rnd() * o1.length)];
      } else if (!B.routed && B.type === 'Diff' && s >= 3 && rnd() < 0.55) {
        var o2 = [];
        for (i = 0; i < s; i++) if (i !== B.slotA && i !== B.slotC) o2.push(i);
        pivot = o2[Math.floor(rnd() * o2.length)];
      }
      return { key: B.key, pivot: pivot };
    }

    function stepRandom(rngFn) {
      if (!frontier.length) return false;
      var snap = cloneSnap();
      var pick = chooseRandomBoxAndPivot(rngFn);
      if (!applyOneBoxNoSnap(pick.key, pick.pivot, false)) return false;
      undoStack.push(snap);
      return true;
    }

    function stepOne() {
      return stepRandom();
    }

    function unrollRandom(rngFn) {
      var snap = cloneSnap();
      if (!frontier.length) {
        // Already finished: reset to Step 0 (preserving undoStack!) so every click explores a fresh random rule sequence!
        var savedStack = undoStack.slice();
        reset();
        undoStack = savedStack;
      }
      var guard = 0;
      while (frontier.length) {
        var pick = chooseRandomBoxAndPivot(rngFn);
        applyOneBoxNoSnap(pick.key, pick.pivot, true);
        guard++;
        if (guard > 60000) throw new Error('Random unroll exceeded 60000 box expansions');
      }
      lastAction = { kind: 'UnrollRandom' };
      undoStack.push(snap);
      return true;
    }

    function unrollAll() {
      return unrollRandom();
    }

    function undo() {
      if (!undoStack.length) return false;
      restoreSnap(undoStack.pop());
      return true;
    }

    function evalCurrentRHS(x) {
      var val = evalSNBasis(N, xC, pC, x);
      neurons.forEach(function (entry) {
        var h = evalForestFn(entry.fn, x);
        if (h > 0) val += fNum(entry.coef) * h;
      });
      frontier.forEach(function (it) {
        val += fNum(it.coef) * evalArbBox(it.box, x);
      });
      return val;
    }

    function getState() {
      var activeWMap = new Map();
      frontier.forEach(function (it) {
        activeWMap.set(it.box.meta.wKey, it.box.meta);
      });
      var activeWList = Array.from(activeWMap.values()).sort(function (a, b) {
        if (b.d !== a.d) return b.d - a.d;
        return a.id - b.id;
      });
      return {
        mode: 'arbitrary',
        N: N, L: L, S: S0, r0: r0, fn0: fn0,
        xC: xC, pC: pC, neurons: neurons,
        frontier: frontier,
        activeWList: activeWList,
        visitedWCount: wRegistry.size,
        stepsCount: stepsCount,
        lastAction: lastAction,
        canUndo: undoStack.length > 0,
        expandArbBox: expandArbBox
      };
    }

    reset();
    return {
      reset: reset,
      clickBox: clickBox,
      stepOne: stepOne,
      stepRandom: stepRandom,
      unrollAll: unrollAll,
      unrollRandom: unrollRandom,
      undo: undo,
      evalCurrentRHS: evalCurrentRHS,
      getState: getState
    };
  }

  return {
    F: F, F0: F0, F1: F1, fAdd: fAdd, fSub: fSub, fMul: fMul, fDiv: fDiv, fNeg: fNeg,
    fIsZero: fIsZero, fNum: fNum, fStr: fStr, fTex: fTex, fCoefTex: fCoefTex, blcm: blcm,
    makeInitFn: makeInitFn, shiftFnPlusX: shiftFnPlusX, shiftFnMinusPair: shiftFnMinusPair,
    evalForestFn: evalForestFn, evalSNBasis: evalSNBasis,
    formatForestFnTex: formatForestFnTex, formatSNBasisTex: formatSNBasisTex,
    solveImplicitW: solveImplicitW, trueSubsetAvgWL: trueSubsetAvgWL,
    enumerateSliceDr: enumerateSliceDr, computeCountingTables: computeCountingTables,
    solveSummary: solveSummary,
    createSmartUnroller: createSmartUnroller,
    createArbitraryUnroller: createArbitraryUnroller
  };
})();
if (typeof module !== 'undefined' && module.exports) module.exports = MaxExpEngine;

/* ---------- Browser Interactive Two-Mode Color-Grouped Unrolling Explorer ---------- */
(function () {
  'use strict';
  if (typeof document === 'undefined' || typeof window === 'undefined') return;
  var E = MaxExpEngine;

  var W_PALETTE = [
    { fg: '#0e5a44', bg: '#eef7f3', border: '#248265', pill: '#d5ebe2' }, // w_1 Emerald
    { fg: '#8a3e08', bg: '#fdf3ea', border: '#c4631c', pill: '#f6dec8' }, // w_2 Amber
    { fg: '#1f447a', bg: '#eef3fa', border: '#3b6cb5', pill: '#d6e3f5' }, // w_3 Indigo
    { fg: '#6d235c', bg: '#f9eff6', border: '#a1408b', pill: '#eed6e8' }, // w_4 Plum
    { fg: '#545e0d', bg: '#f6f7ec', border: '#7d8c18', pill: '#e5e9c8' }, // w_5 Olive
    { fg: '#872024', bg: '#fcf0f0', border: '#bf3b40', pill: '#f5d5d6' }, // w_6 Crimson
    { fg: '#125869', bg: '#edf6f8', border: '#238299', pill: '#d1eaf0' }, // w_7 Cyan
    { fg: '#78351c', bg: '#fbf1ed', border: '#b05634', pill: '#f0d8ce' }, // w_8 Terracotta
    { fg: '#452c7a', bg: '#f2effa', border: '#6c4ab5', pill: '#ded6f3' }, // w_9 Violet
    { fg: '#295c24', bg: '#eff7ee', border: '#448a3d', pill: '#d5ebd3' }, // w_10 Moss
    { fg: '#6e4f07', bg: '#fcf6e8', border: '#a87c14', pill: '#f3e4be' }, // w_11 Ochre
    { fg: '#7a1f49', bg: '#fbf0f5', border: '#b33971', pill: '#f2d4e2' }  // w_12 Berry
  ];
  function colorFor(meta) {
    return W_PALETTE[meta.colorIdx % W_PALETTE.length];
  }
  function styleVarsFor(meta) {
    var c = colorFor(meta);
    return '--w-fg:' + c.fg + ';--w-bg:' + c.bg + ';--w-border:' + c.border + ';--w-pill:' + c.pill + ';';
  }

  function texSpan(tex, displayMode) {
    if (window.katex) {
      try {
        return window.katex.renderToString(tex, { displayMode: !!displayMode, throwOnError: false, strict: 'ignore', output: 'html' });
      } catch (err) { /* fallback */ }
    }
    return '<code>' + tex + '</code>';
  }
  function escapeAttr(s) {
    return String(s).replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }

  function snBasisTermSpans(N, xC, pC) {
    var out = [];
    var pairCounter = 0;
    for (var i = 1; i <= N; i++) {
      if (!E.fIsZero(xC[i])) {
        out.push(texSpan(E.fCoefTex(xC[i], out.length === 0) + 'x_{' + i + '}'));
      }
    }
    for (var a = 1; a <= N; a++) {
      for (var b = a + 1; b <= N; b++) {
        var cp = pC[pairCounter++];
        if (!E.fIsZero(cp)) {
          out.push(texSpan(E.fCoefTex(cp, out.length === 0) + '\\sigma(x_{' + a + '} - x_{' + b + '})'));
        }
      }
    }
    return out;
  }

  function formatWDefTex(meta) {
    var setTex = meta.S.length ? '\\{' + meta.S.join(',') + '\\}' : '\\varnothing';
    var tTex = E.formatForestFnTex(meta.fn);
    return 'd = ' + meta.d + ',\\;\\; S = ' + setTex + ',\\;\\; r = ' + meta.r + ',\\;\\; t = ' + tTex;
  }
  function formatWEqTex(meta) {
    var lhs = meta.S.length
      ? meta.S.map(function (i) { return '\\sigma(x_{' + i + '} - ' + meta.sym + ')'; }).join(' + ')
      : '0';
    if (meta.r > 0) lhs = (meta.S.length ? lhs + ' - ' : '-') + meta.r + '\\,' + meta.sym;
    var tTex = E.formatForestFnTex(meta.fn);
    var rhs = meta.r > 0 ? tTex : '\\sigma\\bigl(' + tTex + '\\bigr)';
    return lhs + ' \\;=\\; ' + rhs;
  }

  function formatGroupTermsSpans(G) {
    var S = G.meta.S, sym = G.meta.sym;
    var s = S.length;
    var spans = [];
    var first = true;
    function pushTerm(coef, bodyTex, wrapParens) {
      if (E.fIsZero(coef)) return;
      var cTex = E.fCoefTex(coef, first);
      var needPar = wrapParens && (!first || coef.n !== 1n || coef.d !== 1n);
      var expr = cTex + (needPar ? '\\bigl(' + bodyTex + '\\bigr)' : bodyTex);
      spans.push(texSpan(expr));
      first = false;
    }
    pushTerm(G.cW, sym, false);
    for (var a = 0; a < s; a++) {
      pushTerm(G.cE[a], '\\sigma(x_{' + S[a] + '} - ' + sym + ')', false);
    }
    for (var a2 = 0; a2 < s; a2++) {
      for (var c2 = a2 + 1; c2 < s; c2++) {
        pushTerm(G.cDiff[a2][c2], '\\sigma(x_{' + S[a2] + '} - ' + sym + ') - \\sigma(x_{' + S[c2] + '} - ' + sym + ')', true);
      }
    }
    for (var a3 = 0; a3 < s; a3++) {
      pushTerm(G.cDelta[a3], '\\sigma(x_{' + S[a3] + '} - ' + sym + ') + ' + sym, true);
    }
    return spans;
  }

  function formatArbBoxTex(B) {
    var S = B.meta.S, sym = B.meta.sym;
    if (B.type === 'W') return sym;
    if (B.type === 'E') return '\\sigma(x_{' + S[B.slotA] + '} - ' + sym + ')';
    if (B.type === 'Delta') return '\\sigma(x_{' + S[B.slotA] + '} - ' + sym + ') + ' + sym;
    return '\\sigma(x_{' + S[B.slotA] + '} - ' + sym + ') - \\sigma(x_{' + S[B.slotC] + '} - ' + sym + ')';
  }

  (function initUnrollWidget() {
    var root = document.getElementById('unroll-widget');
    if (!root) return;

    var state = {
      N: 5,
      S: [3, 4, 5],
      mode: 'smart', // 'smart' | 'arbitrary'
      randomTrials: [],
      smartUnroller: null,
      arbUnroller: null,
      smartSummary: null,
      arbSummary: null
    };

    var phaseMeta = {
      'Sub': {
        btnPrefix: 'Sub',
        title: 'Apply Sub-w and Sub-σ to all terms of this color at once',
        desc: 'Applies Sub-w and Sub-σ (substituting G = t or σ(t)) simultaneously to every bare w and σ(x_v − w) term of '
      },
      'Add_Sub': {
        btnPrefix: 'Add-Sub',
        title: 'Apply Add-Sub to bring all terms of this color into adjacent-difference and last-index-sum form',
        desc: 'Applies Add-Sub (adding and subtracting intermediate σ(x_j − w) terms) so only adjacent differences σ(x_i − w) − σ(x_j − w) and the last-index sum σ(x_{max S} − w) + w remain for '
      },
      'Drop': {
        btnPrefix: 'Drop',
        title: 'Apply Drop-S on adjacent differences and Drop-r on the last-index sum at once',
        desc: 'Applies Drop-S to every adjacent difference σ(x_i − w) − σ(x_j − w) and Drop-r to σ(x_{max S} − w) + w, shrinking |S| + r by 1 for '
      }
    };

    var arbRuleMeta = {
      'Drop_r': { badge: 'Drop-r', label: 'Drop-r (shrink r → r − 1 at this index)', href: '#rule:drop-r' },
      'Drop_S': { badge: 'Drop-S', label: 'Drop-S (shrink |S| → |S| − 1 on this pair)', href: '#rule:drop-s' },
      'Sub_w': { badge: 'Sub-w', label: 'Sub-w (substitute G = t)', href: '#rule:sub-w' },
      'Sub_sig': { badge: 'Sub-σ', label: 'Sub-σ (substitute G)', href: '#rule:sub-sigma' }
    };

    function syncProblem(N, newS) {
      state.N = N;
      if (newS && newS.length >= 1 && newS.length <= N - 1 && newS.every(function (v) { return v >= 1 && v <= N; })) {
        state.S = newS.slice().sort(function (a, b) { return a - b; });
      } else {
        var sLen = Math.min(3, N - 1);
        var arr = [];
        for (var k = N - sLen + 1; k <= N; k++) arr.push(k);
        state.S = arr;
      }
      var inS = {};
      state.S.forEach(function (v) { inS[v] = true; });
      var L = [];
      for (var j = 1; j <= N; j++) if (!inS[j]) L.push(j);

      state.smartUnroller = E.createSmartUnroller(N, L);
      state.arbUnroller = E.createArbitraryUnroller(N, L);
      state.smartSummary = E.solveSummary(N, L, 'smart');
      state.arbSummary = E.solveSummary(N, L, 'arbitrary');
      state.randomTrials = [];
    }

    function activeEngine() {
      return state.mode === 'smart' ? state.smartUnroller : state.arbUnroller;
    }

    function formatArbPreviewHtml(st, B) {
      var rm = arbRuleMeta[B.rule] || { badge: B.rule, label: B.rule, href: '#lem:rules' };
      var exp = st.expandArbBox(B);
      var rhs = [];
      var has = false;
      if (!E.fIsZero(exp.snScale)) {
        rhs.push(texSpan('\\textcolor{#176b52}{' + E.fCoefTex(exp.snScale, true) + '(' + E.formatForestFnTex(B.meta.fn) + ')}'));
        has = true;
      }
      if (!E.fIsZero(exp.neuronScale)) {
        rhs.push(texSpan('\\textcolor{#176b52}{' + E.fCoefTex(exp.neuronScale, !has) + '\\sigma\\bigl(' + E.formatForestFnTex(B.meta.fn) + '\\bigr)}'));
        has = true;
      }
      exp.children.forEach(function (ch) {
        rhs.push(texSpan(E.fCoefTex(ch.factor, !has) + '\\bigl[' + formatArbBoxTex(ch.box) + '\\bigr]'));
        has = true;
      });
      var nonOrderWarn = '';
      var s = B.meta.S.length;
      if (B.type === 'Delta' && B.slotA < s - 1) {
        nonOrderWarn = ' <span class="u-warn-tag">non-last index ' + B.meta.S[B.slotA] + ' &lt; ' + B.meta.S[s - 1] + '</span>';
      } else if (B.type === 'Diff' && B.slotC > B.slotA + 1) {
        nonOrderWarn = ' <span class="u-warn-tag">non-adjacent pair (' + B.meta.S[B.slotA] + ', ' + B.meta.S[B.slotC] + ')</span>';
      }
      return '<span class="u-wrap-inline"><a class="rule-pill" href="' + rm.href + '">' + rm.label + '</a>' +
        nonOrderWarn +
        '<span>' + texSpan(formatArbBoxTex(B)) + '</span><span>' + texSpan('\\longrightarrow') + '</span>' +
        rhs.map(function (sp) { return '<span>' + sp + '</span>'; }).join('') + '</span>';
    }

    function render() {
      var isSmart = state.mode === 'smart';
      var eng = activeEngine();
      var st = eng.getState();
      var N = st.N, L = st.L, S = st.S, r0 = st.r0;
      var setSTex = '\\{' + S.join(',') + '\\}';
      var tLMinusTex = L.map(function (a) { return '-x_{' + a + '}'; }).join(' ');
      var isDone = isSmart ? (st.groupList.length === 0) : (st.frontier.length === 0);

      var curNeuronCount = 0;
      st.neurons.forEach(function (v) { if (!E.fIsZero(v.coef)) curNeuronCount++; });

      var smSum = state.smartSummary;
      var arSum = state.arbSummary;

      var html = [];
      // Header + Mode Switcher
      html.push('<h4><span>Interactive Unrolling Explorer: ' +
        texSpan('N=' + N + ',\\; S=\\{' + S.join(',') + '\\},\\; L=\\{' + L.join(',') + '\\}\\;(r=' + r0 + ')') +
        '</span><span>' +
        (isDone
          ? 'Separated! ' + texSpan(curNeuronCount + '\\text{ neurons}') + ' (' + st.visitedWCount + ' distinct ' + texSpan('w_k') + '\'s visited)'
          : (isSmart ? st.groupList.length + ' colored ' + texSpan('w_k') + (st.groupList.length === 1 ? ' group' : ' groups') + ' active'
                     : st.frontier.length + ' clickable ' + (st.frontier.length === 1 ? 'box' : 'boxes') + ' active')) +
        '</span></h4>');

      // Mode Toggle Bar + Always-Visible "Try Random Unrolling" Button & Comparison Readout
      var trialsHtml = state.randomTrials.length
        ? ' · <span class="u-cmp-arb">Your random runs: <strong>' + state.randomTrials.join(', ') + '</strong> neurons</span>'
        : ' · <span class="u-cmp-arb">No-Add-Sub baseline: <strong>' + arSum.neurons.length + '</strong> neurons</span>';

      html.push('<div class="u-mode-bar">');
      html.push('<div class="w-group" role="group" aria-label="Unrolling mode">' +
        '<button type="button" data-act="setMode" data-mode="smart" aria-pressed="' + isSmart + '">Smart Unrolling (adjacent &amp; last-index Drop)</button>' +
        '<button type="button" data-act="setMode" data-mode="arbitrary" aria-pressed="' + (!isSmart) + '">Arbitrary / Random Unrolling</button>' +
        '<button type="button" class="u-try-rand-btn" data-act="tryRandomNow" title="Run a fresh randomized rule &amp; coordinate order right now and compare against Smart Unrolling">Try random unrolling ↻</button>' +
        '</div>');
      html.push('<div class="u-mode-compare">' +
        '<span class="u-cmp-smart">Smart: <strong>' + smSum.neurons.length + '</strong> neurons (' + smSum.visitedWCount + ' ' + texSpan('w_k') + '\'s)</span>' +
        trialsHtml +
        '</div>');
      html.push('</div>');

      // Problem Selector Toolbar (N and S = { [1], ..., [N] })
      html.push('<div class="w-toolbar">');
      html.push('<div class="w-group"><span class="w-label">Inputs N:</span>');
      [3, 4, 5, 6].forEach(function (nVal) {
        html.push('<button type="button" data-act="setN" data-n="' + nVal + '" aria-pressed="' + (nVal === N) + '">N = ' + nVal + '</button>');
      });
      html.push('</div>');

      html.push('<div class="w-group s-picker" role="group" aria-label="Click numbers to toggle membership in S">' +
        '<span class="s-brace">S = {</span>');
      for (var c = 1; c <= N; c++) {
        var inS = S.indexOf(c) !== -1;
        var tip = inS
          ? (S.length <= 1 ? 'At least 1 coordinate must stay in S' : c + ' ∈ S (click to move to L)')
          : (S.length >= N - 1 ? 'At least 1 coordinate must stay in L = [' + N + '] \\ S' : c + ' ∈ L (click to include in S)');
        html.push('<button type="button" class="s-num" data-act="togCoord" data-c="' + c + '" aria-pressed="' + inS + '" title="' + escapeAttr(tip) + '">' + c + '</button>');
        if (c < N) html.push('<span class="s-comma">,</span>');
      }
      html.push('<span class="s-brace">}</span></div>');
      html.push('</div>');

      // Fixed 2-Row Box for G_{S,r} and explicit RHS -sum_{a in L} x_a
      var gDefSpans = ['<span>' + texSpan('G_{' + setSTex + ',\\,' + r0 + '}(x, w) \\;:=\\;') + '</span>'];
      S.forEach(function (i, idx) {
        gDefSpans.push('<span>' + texSpan((idx > 0 ? '+\\,' : '') + '\\sigma(x_{' + i + '} - w)') + '</span>');
      });
      gDefSpans.push('<span>' + texSpan('-\\,' + r0 + '\\,w') + '</span>');

      html.push('<div class="u-def-box" aria-label="Fixed problem equation G and explicit right-hand side">' +
        '<div class="u-def-row"><span class="u-def-tag">Implicit LHS G</span><div class="u-def-math">' + gDefSpans.join('') + '</div></div>' +
        '<div class="u-def-row"><span class="u-def-tag">Target RHS</span><div class="u-def-math"><span>' + texSpan(tLMinusTex) + '</span></div></div>' +
        '</div>');

      // Controls Bar
      html.push('<div class="step-track" style="justify-content:space-between;">');
      if (isSmart) {
        var cp = st.countsByPhase;
        html.push('<div class="w-group"><span class="w-label">Batch by rule across colors:</span>' +
          '<button type="button" data-act="wave" data-phase="Sub" ' + (cp.Sub === 0 ? 'disabled' : '') + '>All Sub (' + cp.Sub + ')</button>' +
          '<button type="button" data-act="wave" data-phase="Add_Sub" ' + (cp.Add_Sub === 0 ? 'disabled' : '') + '>All Add-Sub (' + cp.Add_Sub + ')</button>' +
          '<button type="button" data-act="wave" data-phase="Drop" ' + (cp.Drop === 0 ? 'disabled' : '') + '>All Drop (' + cp.Drop + ')</button>' +
          '</div>');
      } else {
        html.push('<span class="w-label">Click any box manually, or hit Unroll (random rules) ↻ repeatedly to sample different rule orders:</span>');
      }
      html.push('<div class="w-group">' +
        '<button type="button" data-act="undo" ' + (!st.canUndo ? 'disabled' : '') + '>← Undo</button>' +
        '<button type="button" data-act="stepOne" ' + (isDone ? 'disabled' : '') + '>' + (isSmart ? 'Next color step' : '1 random rule') + '</button>' +
        '<button type="button" data-act="unrollAll" ' + (isSmart && isDone ? 'disabled' : '') + '>' + (isSmart ? 'Unroll all (Smart) →' : (isDone ? 'Re-roll random unroll ↻' : 'Unroll (random rules) ↻')) + '</button>' +
        '<button type="button" data-act="reset" ' + (st.stepsCount === 0 ? 'disabled' : '') + '>Reset</button>' +
        '</div>');
      html.push('</div>');

      // Live <=> Formula Card (using colored w_1 for root!)
      var rootMeta = { id: 1, sym: 'w_{1}', colorIdx: 0, S: S, r: r0, d: N, fn: st.fn0 };
      var rootCol = colorFor(rootMeta);
      var w1Colored = '\\textcolor{' + rootCol.fg + '}{w_{1}}';
      var graySpans = ['<span>' + texSpan('G_{' + setSTex + ',\\,' + r0 + '}\\bigl(x,\\,' + w1Colored + '\\bigr) \\;=\\;') + '</span>'];
      S.forEach(function (i, idx) {
        graySpans.push('<span>' + texSpan((idx > 0 ? '+\\,' : '') + '\\sigma(x_{' + i + '} - ' + w1Colored + ')') + '</span>');
      });
      graySpans.push('<span>' + texSpan('-\\,' + r0 + '\\,' + w1Colored + ' \\;=\\; ' + tLMinusTex) + '</span>');

      html.push('<div class="u-iff-card' + (isDone ? ' is-done' : '') + '">');
      html.push('<div class="u-plugged-gray">' +
        '<div class="u-def-math">' + graySpans.join('') + '</div>' +
        '<span class="u-plugged-note">' + texSpan(w1Colored + ':\\; d=' + N + ',\\; S=' + setSTex + ',\\; r=' + r0 + ',\\; t=' + tLMinusTex) + ' &ensp;·&ensp; initial Sub-w (&times;' + N + ') below</span>' +
        '</div>');

      html.push('<div class="u-live-eq">');
      html.push('<span class="u-lhs">' + texSpan('\\Longleftrightarrow\\quad ' + N + '\\,' + w1Colored + ' \\;=\\;') + '</span>');

      var hasTerm = false;
      // 1) Explicit S_N terms
      var snSpans = snBasisTermSpans(N, st.xC, st.pC);
      if (snSpans.length > 0) {
        var chunkCls = st.stepsCount === 0 ? 'u-gray-t' : 'u-exp-chunk';
        snSpans.forEach(function (sp) { html.push('<span class="' + chunkCls + '">' + sp + '</span>'); });
        hasTerm = true;
      }

      // 2) Emitted explicit depth-2 ReLU neurons sigma(h) — always show all!
      var nList = [];
      st.neurons.forEach(function (v) { if (!E.fIsZero(v.coef)) nList.push(v); });
      nList.forEach(function (entry) {
        var cTex = E.fCoefTex(entry.coef, !hasTerm);
        var hTex = E.formatForestFnTex(entry.fn);
        html.push('<span class="u-exp-chunk">' + texSpan(cTex + '\\sigma\\bigl(' + hTex + '\\bigr)') + '</span>');
        hasTerm = true;
      });

      // 3) Implicit terms: Color-Grouped Clusters in Smart Mode vs Individual Boxes in Arbitrary Mode — always show all!
      if (isSmart) {
        st.groupList.forEach(function (item) {
          var G = item.group, ph = item.phase, meta = G.meta;
          var pm = phaseMeta[ph];
          var termSpans = formatGroupTermsSpans(G);
          if (!termSpans.length) return;
          var leadPlus = hasTerm ? '<span class="u-plus">+</span>' : '';
          html.push(leadPlus +
            '<div class="w-cluster' + (G.fresh ? ' is-fresh' : '') + '" style="' + styleVarsFor(meta) + '" data-wkey="' + escapeAttr(meta.wKey) + '">' +
            '<div class="w-cluster-terms">' + termSpans.map(function (sp) { return '<span>' + sp + '</span>'; }).join('') + '</div>' +
            '<button type="button" class="w-cluster-btn" data-gkey="' + escapeAttr(meta.wKey) + '" title="' + escapeAttr(pm.title) + '">' +
            pm.btnPrefix + ' w<sub>' + meta.id + '</sub></button>' +
            '</div>');
          hasTerm = true;
        });
      } else {
        st.frontier.forEach(function (it) {
          var B = it.box, meta = B.meta;
          var rm = arbRuleMeta[B.rule] || { badge: B.rule, label: B.rule };
          var cTex = E.fCoefTex(it.coef, !hasTerm);
          var bTex = formatArbBoxTex(B);
          var nonOrder = (B.type === 'Delta' && B.slotA < meta.S.length - 1) || (B.type === 'Diff' && B.slotC > B.slotA + 1);
          html.push('<span class="u-term">');
          if (cTex.trim()) html.push('<span class="u-coef">' + texSpan(cTex) + '</span>');
          html.push('<button type="button" class="u-box u-box-colored' + (it.fresh ? ' is-fresh' : '') + (nonOrder ? ' is-unrestricted' : '') + '" style="' + styleVarsFor(meta) + '" data-bkey="' + escapeAttr(B.key) + '" title="' + escapeAttr(rm.label) + '">' +
            '<span class="u-box-math">' + texSpan(bTex) + '</span>' +
            '<span class="u-box-rule">' + rm.badge + '</span>' +
            '</button>');
          html.push('</span>');
          hasTerm = true;
        });
      }
      if (!hasTerm) html.push('<span>0</span>');
      html.push('</div>'); // end .u-live-eq

      // Status / Hover Inspector Line
      var defaultInspectHtml = '';
      if (isSmart) {
        if (st.lastAction) {
          if (st.lastAction.kind === 'UnrollAll') {
            defaultInspectHtml = '<strong>Completed Smart Unrolling:</strong> Applied <span class="rule-pill">Drop-S</span> only on adjacent indices and <span class="rule-pill">Drop-r</span> only on the last index across <strong>' + st.visitedWCount + '</strong> distinct ' + texSpan('w_k') + '\'s, emitting <strong>' + curNeuronCount + '</strong> second-hidden-layer neurons.';
          } else if (st.lastAction.kind.indexOf('Wave_') === 0) {
            var wp = st.lastAction.kind.slice(5);
            defaultInspectHtml = '<strong>Batch ' + phaseMeta[wp].btnPrefix + ':</strong> Advanced ' + st.lastAction.count + ' colored ' + texSpan('w_k') + ' groups simultaneously.';
          } else {
            var am = st.lastAction.meta;
            defaultInspectHtml = '<strong>Step ' + st.stepsCount + ':</strong> Applied <strong>' + phaseMeta[st.lastAction.kind].btnPrefix + '</strong> on <span class="w-chip" style="' + styleVarsFor(am) + '">w<sub>' + am.id + '</sub></span> (' + texSpan(formatWDefTex(am)) + ').';
          }
        } else {
          defaultInspectHtml = '<strong>Smart Unrolling Mode (starting after initial <span class="rule-pill">Sub-w</span> &times; ' + N + '):</strong> All terms with the same ' + texSpan('w_k') + ' share a color and stand together. Click a color\'s Add-Sub, Drop, or Sub button to transform all terms of that color at once.';
        }
      } else {
        if (st.lastAction && st.lastAction.kind === 'UnrollRandom') {
          defaultInspectHtml = '<strong>Completed Random Unrolling:</strong> Randomized <span class="rule-pill">Drop-S</span> / <span class="rule-pill">Drop-r</span> and <span class="rule-pill">Add-Sub</span> coordinate choices visited <strong>' + st.visitedWCount + '</strong> distinct ' + texSpan('w_k') + '\'s (vs <strong>' + smSum.visitedWCount + '</strong> in Smart mode) and emitted <strong>' + curNeuronCount + '</strong> second-hidden-layer neurons (vs <strong>' + smSum.neurons.length + '</strong> in Smart mode). Click <strong>Re-roll random unroll ↻</strong> to sample another random rule sequence!';
        } else if (st.lastAction && st.lastAction.box) {
          var pv = st.lastAction.exp && st.lastAction.exp.pivotSlot !== undefined
            ? ' (applying Sub-w then Add-Sub with σ(x_' + st.lastAction.box.meta.S[st.lastAction.exp.pivotSlot] + ' − w) at random coordinate ' + st.lastAction.box.meta.S[st.lastAction.exp.pivotSlot] + ')'
            : '';
          defaultInspectHtml = '<strong>Step ' + st.stepsCount + pv + ':</strong> ' + formatArbPreviewHtml(st, st.lastAction.box);
        } else {
          defaultInspectHtml = '<strong>Arbitrary / Random Unrolling Mode (starting after initial <span class="rule-pill">Sub-w</span> &times; ' + N + '):</strong> Click any box directly, or hit <strong>Unroll (random rules) ↻</strong> repeatedly—each run picks random box and coordinate orders, landing on different valid depth-2 formulas for ' + texSpan('W_L') + ' that you can compare directly against Smart Unrolling\'s <strong>' + smSum.neurons.length + '</strong> neurons.';
        }
      }
      html.push('<div class="u-inspector" id="uw-inspector">' + defaultInspectHtml + '</div>');
      html.push('</div>'); // end .u-iff-card

      // Active w_k List Panel (colored definitions + quick action buttons)
      var activeList = isSmart
        ? st.groupList.map(function (it) { return { meta: it.group.meta, phase: it.phase }; })
        : st.activeWList.map(function (m) { return { meta: m, phase: null }; });

      html.push('<div class="w-legend-panel" aria-label="Color-coded list of active implicit solutions w_k">');
      html.push('<div class="w-legend-head"><span>Active implicit solutions ' + texSpan('w_k') + ' in the formula (' + activeList.length + ' active, ' + st.visitedWCount + ' total visited)</span>' +
        '<span>' + (isSmart ? 'Sorted active set S = (i₁ &lt; … &lt; i_s)' : 'Unrestricted deletion orders') + '</span></div>');
      if (activeList.length === 0) {
        html.push('<p class="w-legend-empty">Zero implicit ' + texSpan('w_k') + '\'s remain—every term in the formula above is now explicitly represented with two hidden ReLU layers.</p>');
      } else {
        html.push('<div class="w-legend-list">');
        activeList.forEach(function (entry) {
          var m = entry.meta;
          var btnHtml = '';
          if (isSmart && entry.phase) {
            var pm2 = phaseMeta[entry.phase];
            btnHtml = '<button type="button" class="w-cluster-btn" data-gkey="' + escapeAttr(m.wKey) + '" title="' + escapeAttr(pm2.title) + '">' +
              pm2.btnPrefix + ' w<sub>' + m.id + '</sub></button>';
          }
          html.push('<div class="w-legend-row" style="' + styleVarsFor(m) + '">' +
            '<span class="w-chip" style="' + styleVarsFor(m) + '">w<sub>' + m.id + '</sub></span>' +
            '<div class="w-legend-math">' + texSpan(formatWDefTex(m)) + ' &ensp;<small class="w-eq-hint">solving ' + texSpan(formatWEqTex(m)) + '</small></div>' +
            btnHtml +
            '</div>');
        });
        html.push('</div>');
      }
      html.push('</div>');

      root.innerHTML = html.join('');
    }

    root.addEventListener('click', function (ev) {
      var gBtn = ev.target.closest('button[data-gkey]');
      if (gBtn) {
        if (state.smartUnroller.actOnGroup(gBtn.getAttribute('data-gkey'))) render();
        return;
      }
      var bBtn = ev.target.closest('button[data-bkey]');
      if (bBtn) {
        if (state.arbUnroller.clickBox(bBtn.getAttribute('data-bkey'))) render();
        return;
      }
      var b = ev.target.closest('button[data-act]');
      if (!b) return;
      var act = b.getAttribute('data-act');
      if (act === 'setMode') {
        var newMode = b.getAttribute('data-mode');
        if (newMode !== state.mode) {
          state.mode = newMode;
          render();
        }
      } else if (act === 'tryRandomNow') {
        state.mode = 'arbitrary';
        state.arbUnroller.unrollRandom();
        var stR = state.arbUnroller.getState();
        var cntR = 0;
        stR.neurons.forEach(function (v) { if (!E.fIsZero(v.coef)) cntR++; });
        state.randomTrials.push(cntR);
        if (state.randomTrials.length > 8) state.randomTrials.shift();
        render();
      } else if (act === 'setN') {
        var newN = +b.getAttribute('data-n');
        var keptS = state.S.filter(function (v) { return v <= newN; });
        if (keptS.length === 0 || keptS.length >= newN) syncProblem(newN, null);
        else syncProblem(newN, keptS);
        render();
      } else if (act === 'togCoord') {
        var c = +b.getAttribute('data-c');
        var curS = state.S.slice();
        var pos = curS.indexOf(c);
        if (pos !== -1) {
          if (curS.length <= 1) return;
          curS.splice(pos, 1);
        } else {
          if (curS.length >= state.N - 1) return;
          curS.push(c);
        }
        syncProblem(state.N, curS);
        render();
      } else if (act === 'wave') {
        var ph = b.getAttribute('data-phase');
        if (state.smartUnroller.applyPhaseWave(ph)) render();
      } else if (act === 'undo') {
        if (activeEngine().undo()) render();
      } else if (act === 'stepOne') {
        if (activeEngine().stepOne()) render();
      } else if (act === 'unrollAll') {
        if (activeEngine().unrollAll()) {
          if (state.mode === 'arbitrary') {
            var stA2 = state.arbUnroller.getState();
            var cntA2 = 0;
            stA2.neurons.forEach(function (v) { if (!E.fIsZero(v.coef)) cntA2++; });
            state.randomTrials.push(cntA2);
            if (state.randomTrials.length > 8) state.randomTrials.shift();
          }
          render();
        }
      } else if (act === 'reset') {
        activeEngine().reset();
        render();
      }
    });

    // Hover preview on Smart color buttons and Arbitrary boxes
    var lastHoverId = null;
    root.addEventListener('mouseover', function (ev) {
      var gBtn = ev.target.closest('button[data-gkey]');
      var bBtn = ev.target.closest('button[data-bkey]');
      var hid = gBtn ? ('G:' + gBtn.getAttribute('data-gkey')) : (bBtn ? ('B:' + bBtn.getAttribute('data-bkey')) : null);
      if (hid === lastHoverId) return;
      lastHoverId = hid;
      var insp = document.getElementById('uw-inspector');
      if (!insp) return;

      if (gBtn && state.mode === 'smart') {
        var wk = gBtn.getAttribute('data-gkey');
        var st = state.smartUnroller.getState();
        var found = null;
        for (var i = 0; i < st.groupList.length; i++) {
          if (st.groupList[i].group.wKey === wk) { found = st.groupList[i]; break; }
        }
        if (found) {
          var pm = phaseMeta[found.phase];
          var m = found.group.meta;
          insp.classList.add('is-preview');
          insp.innerHTML = '<strong>Click ' + pm.btnPrefix + ' w<sub>' + m.id + '</sub>:</strong> ' +
            pm.desc + '<span class="w-chip" style="' + styleVarsFor(m) + '">w<sub>' + m.id + '</sub></span> (' + texSpan(formatWDefTex(m)) + ').';
        }
      } else if (bBtn && state.mode === 'arbitrary') {
        var bk = bBtn.getAttribute('data-bkey');
        var stA = state.arbUnroller.getState();
        var foundB = null;
        for (var j = 0; j < stA.frontier.length; j++) {
          if (stA.frontier[j].box.key === bk) { foundB = stA.frontier[j].box; break; }
        }
        if (foundB) {
          insp.classList.add('is-preview');
          insp.innerHTML = '<strong>Click to apply:</strong> ' + formatArbPreviewHtml(stA, foundB);
        }
      } else {
        insp.classList.remove('is-preview');
      }
    });

    // Default to N = 5, S = {3, 4, 5} (|S| = 3, r = 2) so non-adjacent routing & 42 vs 51 neuron gap are immediately visible!
    syncProblem(5, [3, 4, 5]);
    render();
  })();
})();
