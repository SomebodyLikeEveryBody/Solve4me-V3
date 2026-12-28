"use strict";

// src/cli/main.ts
var import_node_fs2 = require("node:fs");
var import_node_readline = require("node:readline");

// src/core/terms.ts
function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}
function num(p, q2 = 1n) {
  if (q2 === 0n) throw new Error("Division by zero");
  if (q2 < 0n) {
    p = -p;
    q2 = -q2;
  }
  const g = gcd(p, q2) || 1n;
  return { t: "num", p: p / g, q: q2 / g };
}
var op = (o, ...args) => ({ t: "op", op: o, args });
var sym = (name) => ({ t: "sym", name });
function fold(t) {
  if (t.t === "num") return num(t.p, t.q);
  if (t.t !== "op") return t;
  const args = t.args.map(fold);
  const n = args.every((a) => a.t === "num") ? args : null;
  if (n) {
    switch (t.op) {
      case "add":
        return num(n[0].p * n[1].q + n[1].p * n[0].q, n[0].q * n[1].q);
      case "sub":
        return num(n[0].p * n[1].q - n[1].p * n[0].q, n[0].q * n[1].q);
      case "mul":
        return num(n[0].p * n[1].p, n[0].q * n[1].q);
      case "div":
        if (n[1].p === 0n) break;
        return num(n[0].p * n[1].q, n[0].q * n[1].p);
      case "neg":
        return num(-n[0].p, n[0].q);
      case "pow":
        if (n[1].q === 1n && n[1].p >= 0n) return num(n[0].p ** n[1].p, n[0].q ** n[1].p);
    }
  }
  return { t: "op", op: t.op, args };
}
function formatDecimal(t, places) {
  if (t.t !== "num") return show(t);
  const scaled = t.p * 10n ** BigInt(places) / t.q;
  const sign = scaled < 0n ? "-" : "";
  const digits = (scaled < 0n ? -scaled : scaled).toString().padStart(places + 1, "0");
  return places === 0 ? sign + digits : `${sign}${digits.slice(0, -places)}.${digits.slice(-places)}`;
}
function key(t) {
  switch (t.t) {
    case "num":
      return t.q === 1n ? `${t.p}` : `${t.p}/${t.q}`;
    case "sym":
      return t.name;
    case "var":
      return `?${t.name}`;
    case "set":
      return `#${t.name}`;
    case "op":
      return `${t.op}(${t.args.map(key).join(",")})`;
  }
}
var SET_GLYPH = { N: "\u2115", Z: "\u2124", Q: "\u211A", R: "\u211D", C: "\u2102" };
var REL_GLYPH = {
  in: "\u2208",
  notin: "\u2209",
  subset: "\u2282",
  lt: "<",
  le: "\u2264",
  gt: ">",
  ge: "\u2265",
  eq: "=",
  neq: "\u2260"
};
var PREC = {
  implies: 1,
  or: 2,
  and: 3,
  not: 4,
  add: 6,
  sub: 6,
  union: 6,
  setminus: 6,
  mul: 7,
  div: 7,
  inter: 7,
  neg: 8,
  pow: 9
};
function wrap(child, parentPrec) {
  const s = show(child);
  const p = child.t === "op" ? PREC[child.op] ?? 10 : 10;
  return p < parentPrec || p === parentPrec && parentPrec === 9 ? `(${s})` : s;
}
function show(t) {
  switch (t.t) {
    case "num":
      return t.q === 1n ? `${t.p}` : `${t.p}/${t.q}`;
    case "sym":
      return t.name;
    case "var":
      return t.name;
    case "set":
      return SET_GLYPH[t.name];
    case "op": {
      const a = t.args;
      if (REL_GLYPH[t.op]) return `${show(a[0])} ${REL_GLYPH[t.op]} ${show(a[1])}`;
      if (t.op.startsWith("is:")) return `${show(a[0])} is ${t.op.slice(3)}`;
      switch (t.op) {
        case "not": {
          const inner = a[0];
          if (inner.t === "op" && inner.op === "eq") return `${show(inner.args[0])} \u2260 ${show(inner.args[1])}`;
          if (inner.t === "op" && inner.op === "in") return `${show(inner.args[0])} \u2209 ${show(inner.args[1])}`;
          if (inner.t === "op" && (REL_GLYPH[inner.op] || inner.op.startsWith("is:"))) return `\xAC(${show(inner)})`;
          return `\xAC${wrap(inner, 5)}`;
        }
        case "and":
          return `${wrap(a[0], 3)} \u2227 ${wrap(a[1], 3)}`;
        case "or":
          return `${wrap(a[0], 2)} \u2228 ${wrap(a[1], 2)}`;
        case "implies":
          return `${wrap(a[0], 2)} \u21D2 ${wrap(a[1], 1)}`;
        case "add":
          return `${wrap(a[0], 6)} + ${wrap(a[1], 7)}`;
        case "sub":
          return `${wrap(a[0], 6)} - ${wrap(a[1], 7)}`;
        case "mul":
          return `${wrap(a[0], 7)}\xB7${wrap(a[1], 8)}`;
        case "div":
          return `${wrap(a[0], 7)}/${wrap(a[1], 8)}`;
        case "neg":
          return `-${wrap(a[0], 8)}`;
        case "pow":
          return `${wrap(a[0], 9)}^${wrap(a[1], 9)}`;
        case "apply":
          return `${show(a[0])}(${a.slice(1).map(show).join(", ")})`;
        case "Pow":
          return `\u{1D4AB}(${show(a[0])})`;
        case "FA":
          return `\u{1D4D5}_A(${show(a[0])} \u2192 ${show(a[1])})`;
        case "Fun":
          return `\u{1D4D5}(${show(a[0])} \u2192 ${show(a[1])})`;
        case "icc":
          return `[${show(a[0])}, ${show(a[1])}]`;
        case "ioo":
          return `]${show(a[0])}, ${show(a[1])}[`;
        case "ico":
          return `[${show(a[0])}, ${show(a[1])}[`;
        case "ioc":
          return `]${show(a[0])}, ${show(a[1])}]`;
        case "finite":
          return `{${a.map(show).join(", ")}}`;
        case "union":
          return `${wrap(a[0], 6)} \u222A ${wrap(a[1], 7)}`;
        case "setminus":
          return `${wrap(a[0], 6)} \u2216 ${wrap(a[1], 7)}`;
        case "inter":
          return `${wrap(a[0], 7)} \u2229 ${wrap(a[1], 8)}`;
        case "pi":
          return "\u03C0";
      }
      if (t.op === "fn:sqrt") {
        const r = a[0];
        const atom2 = r.t === "num" && r.q === 1n && r.p >= 0n || r.t === "sym" || r.t === "var" || r.t === "op" && r.op === "pi";
        return atom2 ? `\u221A${show(r)}` : `\u221A(${show(r)})`;
      }
      if (t.op.startsWith("fn:")) return `${t.op.slice(3)}(${a.map(show).join(", ")})`;
      return `${t.op}(${a.map(show).join(", ")})`;
    }
  }
}
function isGround(t) {
  if (t.t === "var") return false;
  return t.t !== "op" || t.args.every(isGround);
}
function symbolsOf(t, out = /* @__PURE__ */ new Set()) {
  if (t.t === "sym") out.add(t.name);
  if (t.t === "op") t.args.forEach((a) => symbolsOf(a, out));
  return out;
}
function substitute(t, s) {
  switch (t.t) {
    case "var": {
      const v = s.get(t.name);
      return v ? substitute(v, s) : t;
    }
    case "op":
      return fold({ t: "op", op: t.op, args: t.args.map((a) => substitute(a, s)) });
    default:
      return t;
  }
}
function replaceSymbols(t, values) {
  if (t.t === "sym") return values.get(t.name) ?? t;
  if (t.t === "op") return fold({ t: "op", op: t.op, args: t.args.map((a) => replaceSymbols(a, values)) });
  return t;
}
function walk(t, s) {
  while (t.t === "var" && s.has(t.name)) t = s.get(t.name);
  return t;
}
function occurs(name, t, s) {
  t = walk(t, s);
  if (t.t === "var") return t.name === name;
  return t.t === "op" && t.args.some((a) => occurs(name, a, s));
}
function unify(a, b, s) {
  a = walk(a, s);
  b = walk(b, s);
  if (a.t === "var") {
    if (b.t === "var" && b.name === a.name) return s;
    if (occurs(a.name, b, s)) return null;
    return new Map(s).set(a.name, b);
  }
  if (b.t === "var") return unify(b, a, s);
  if (a.t !== b.t) return null;
  if (a.t === "op") {
    const bo = b;
    if (a.op !== bo.op || a.args.length !== bo.args.length) return null;
    let cur = s;
    for (let i = 0; i < a.args.length && cur; i++) cur = unify(a.args[i], bo.args[i], cur);
    return cur;
  }
  return key(a) === key(b) ? s : null;
}
var renameCounter = 0;
function renamer() {
  const suffix = `#${++renameCounter}`;
  const go = (t) => {
    if (t.t === "var") return { t: "var", name: t.name + suffix };
    if (t.t === "op") return { t: "op", op: t.op, args: t.args.map(go) };
    return t;
  };
  return go;
}
function canonical(p) {
  if (p.t !== "op") return p;
  const a = p.args.map(canonical);
  switch (p.op) {
    case "gt":
      return op("lt", a[1], a[0]);
    case "ge":
      return op("le", a[1], a[0]);
    case "notin":
      return op("not", op("in", a[0], a[1]));
    case "neq":
      return op("not", op("eq", a[0], a[1]));
  }
  return { t: "op", op: p.op, args: a };
}

// src/cas/giac-runtime.ts
var provider = null;
var instance = null;
function setGiacProvider(p) {
  provider = p;
  instance = null;
}
function giac() {
  if (!provider) return Promise.reject(new Error("Giac is not available in this environment"));
  instance ?? (instance = provider().catch((e) => {
    instance = null;
    throw e;
  }));
  return instance;
}
function startGiac(wasm, runLoader) {
  return new Promise((resolve) => {
    const g = globalThis;
    g.window ?? (g.window = globalThis);
    g.self ?? (g.self = globalThis);
    g.innerWidth ?? (g.innerWidth = 800);
    g.innerHeight ?? (g.innerHeight = 600);
    g.document ?? (g.document = {
      getElementById: () => null,
      createElement: () => ({ getContext: () => null, style: {} }),
      addEventListener() {
      },
      body: { appendChild() {
      } }
    });
    const module2 = {
      wasmBinary: wasm,
      // given directly: no fetch(), which file:// forbids
      print() {
      },
      printErr() {
      },
      onRuntimeInitialized() {
        const ccall = module2.ccall;
        resolve((cmd) => ccall("caseval", "string", ["string"], [cmd]));
      }
    };
    g.__giacModule = module2;
    runLoader();
  });
}

// src/cas/giac.ts
function toGiac(t) {
  switch (t.t) {
    case "num":
      return t.q === 1n ? `${t.p}` : `(${t.p}/${t.q})`;
    case "sym":
      return `s4m_${t.name}`;
    case "op": {
      const a = t.args.map(toGiac);
      switch (t.op) {
        case "add":
          return `(${a[0]}+${a[1]})`;
        case "sub":
          return `(${a[0]}-${a[1]})`;
        case "mul":
          return `(${a[0]}*${a[1]})`;
        case "div":
          return `(${a[0]}/${a[1]})`;
        case "neg":
          return `(-${a[0]})`;
        case "pow":
          return `(${a[0]}^${a[1]})`;
        case "pi":
          return "pi";
      }
      if (t.op.startsWith("fn:")) return `${t.op.slice(3)}(${a[0]})`;
    }
  }
  throw new Error(`Cannot be translated for Giac: ${show(t)}`);
}
function fromGiac(s) {
  return s.replace(/=[-+]?\d+(\.\d+)?(e[-+]?\d+)?$/, "").replace(/s4m_/g, "").replace(/abs\(([^()]+)\)/g, "|$1|").replace(/sqrt\(([\w.]+)\)/g, "\u221A$1").replace(/sqrt\(/g, "\u221A(").replace(/\bpi\b/g, "\u03C0").replace(/\*/g, "\xB7");
}
function variablesOf(t, out = /* @__PURE__ */ new Set()) {
  if (t.t === "sym") out.add(t.name);
  if (t.t === "op") t.args.forEach((a) => variablesOf(a, out));
  return out;
}
async function evaluate(expr) {
  const ev = await giac();
  const r = ev(`simplify(${toGiac(expr)})`);
  if (/error|Error|undef/.test(r)) throw new Error(`Giac: ${r}`);
  return fromGiac(r);
}
async function differenceIsZero(a, b) {
  let cmd;
  try {
    cmd = `simplify((${toGiac(a)})-(${toGiac(b)}))`;
  } catch {
    return false;
  }
  const ev = await giac();
  return fromGiac(ev(cmd)) === "0";
}
async function approximateExact(expr, digits) {
  const ev = await giac();
  const g = toGiac(expr);
  if (fromGiac(ev(`simplify(${g})`)) === "0") return { value: { t: "num", p: 0n, q: 1n }, places: 0 };
  const e = decimalExponent(fromGiac(ev(`evalf(abs(${g}),30)`)));
  if (e === null) throw new Error(`approx: Giac could not evaluate ${show(expr)}`);
  const places = digits - 1 - e;
  if (places >= 0) return { value: await roundExact(expr, "round", places), places };
  const unit = 10n ** BigInt(-places);
  const k = await roundExact({ t: "op", op: "div", args: [expr, { t: "num", p: unit, q: 1n }] }, "round", 0);
  return { value: { t: "num", p: k.p * unit, q: 1n }, places: 0 };
}
function decimalExponent(s) {
  const m = /^(\d+)(?:\.(\d*))?(?:e([+-]?\d+))?$/.exec(s.trim());
  if (!m) return null;
  const int = m[1].replace(/^0+/, "");
  const frac = m[2] ?? "";
  const shift = Number(m[3] ?? "0");
  if (int) return int.length - 1 + shift;
  const lead = frac.search(/[1-9]/);
  return lead < 0 ? null : -(lead + 1) + shift;
}
async function roundExact(expr, kind, places) {
  const ev = await giac();
  const g = toGiac(expr);
  if (fromGiac(ev(`simplify(im(${g}))`)) !== "0") throw new Error(`${kind}: a real number is expected`);
  const scaled = `(${g})*10^${places}`;
  const denominator = 10n ** BigInt(places);
  const exact = /^(-?\d+)(?:\/(\d+))?$/.exec(fromGiac(ev(`simplify(${scaled})`)));
  if (exact) {
    const k2 = roundRational(BigInt(exact[1]), BigInt(exact[2] ?? "1"), kind);
    return { t: "num", p: k2, q: denominator };
  }
  const magnitude = parseDecimal(fromGiac(ev(`evalf(abs(${scaled}),20)`)));
  const integerDigits = magnitude ? magnitude.int.toString().length : 1;
  const value = parseDecimal(fromGiac(ev(`evalf(${scaled},${integerDigits + 40})`)));
  if (!value) throw new Error(`${kind}: Giac could not evaluate ${show(expr)}`);
  const frac = value.frac.padEnd(30, "0").slice(0, 30);
  const ambiguous = kind === "round" ? /^(49{29}|50{29})$/.test(frac) : /^(0{30}|9{30})$/.test(frac);
  if (ambiguous) {
    throw new Error(`${kind}: ${show(expr)} is too close to a rounding boundary to be rounded exactly`);
  }
  const fracIsZero = /^0+$/.test(frac);
  let k;
  if (kind === "round") k = value.int + (frac >= "5" ? 1n : 0n);
  else if (kind === "floor") k = value.neg && !fracIsZero ? value.int + 1n : value.int;
  else k = !value.neg && !fracIsZero ? value.int + 1n : value.int;
  return { t: "num", p: value.neg ? -k : k, q: denominator };
}
function roundRational(p, q2, kind) {
  const floorDiv2 = (a, b) => a >= 0n ? a / b : -((-a + b - 1n) / b);
  if (kind === "floor") return floorDiv2(p, q2);
  if (kind === "ceil") return -floorDiv2(-p, q2);
  const abs2 = p < 0n ? -p : p;
  const r = (2n * abs2 + q2) / (2n * q2);
  return p < 0n ? -r : r;
}
function parseDecimal(s) {
  const m = /^(-)?(\d+)(?:\.(\d*))?(?:e([+-]?\d+))?$/.exec(s.trim());
  if (!m) return null;
  let digits = m[2] + (m[3] ?? "");
  let point = m[2].length + Number(m[4] ?? 0);
  if (point < 0) {
    digits = "0".repeat(-point) + digits;
    point = 0;
  }
  if (point > digits.length) digits = digits.padEnd(point, "0");
  return { neg: m[1] === "-", int: BigInt(digits.slice(0, point) || "0"), frac: digits.slice(point) };
}
async function complexSquareRoots(value) {
  const ev = await giac();
  return fromGiac(ev(`csolve(z^2=${toGiac(value)},z)`).replace(/^list\[|\]$/g, "")).replace(/,/g, " and ");
}
async function factorOver(expr, field) {
  const vars = [...variablesOf(expr)];
  if (vars.length !== 1) throw new Error("factor: a polynomial in a single variable is expected");
  const ev = await giac();
  const x = `s4m_${vars[0]}`;
  const p = toGiac(expr);
  const giacError = (r) => /error|Error|undef/.test(r);
  if (field === "C") {
    const r = ev(`cfactor(${p})`);
    if (giacError(r)) throw new Error(`Giac: ${r}`);
    return fromGiac(r);
  }
  const list = ev(`factors(${p})`);
  if (giacError(list)) throw new Error(`Giac: ${list}`);
  const items = splitTopLevel(list.replace(/^\[|\]$/g, ""));
  const pairs = [];
  for (let i = 0; i < items.length; i += 2) pairs.push([items[i], Number(items[i + 1])]);
  const parts = [];
  for (const [f, m] of pairs) {
    const pieces = field === "Q" ? [f] : realFactors(ev, f, x);
    for (const piece of pieces) parts.push(m > 1 ? `(${piece})^${m}` : `(${piece})`);
  }
  const out = parts.map((s) => /^\(-?\d+\)$/.test(s) ? s.slice(1, -1) : s).join("*");
  return fromGiac(out);
}
function realFactors(ev, f, x) {
  const deg = Number(ev(`degree(${f},${x})`));
  if (!(deg >= 2)) return [f];
  const roots = splitTopLevel(ev(`csolve(${f}=0,${x})`).replace(/^list\[|\]$/g, ""));
  if (roots.length !== deg) return [f];
  const real = roots.filter((r) => ev(`im(${r})`) === "0");
  const complex = roots.filter((r) => ev(`im(${r})`) !== "0");
  const out = real.map((r) => ev(`${x}-(${r})`));
  const used = /* @__PURE__ */ new Set();
  complex.forEach((z, i) => {
    if (used.has(i)) return;
    const j = complex.findIndex((w, k) => k !== i && !used.has(k) && ev(`simplify((${w})-conj(${z}))`) === "0");
    if (j < 0) return;
    used.add(i).add(j);
    out.push(ev(`simplify(expand((${x}-(${z}))*(${x}-(${complex[j]}))))`));
  });
  return used.size === complex.length ? out : [f];
}
function splitTopLevel(s) {
  const out = [];
  let depth = 0;
  let cur = "";
  for (const c of s) {
    if (c === "(" || c === "[") depth++;
    if (c === ")" || c === "]") depth--;
    if (c === "," && depth === 0) {
      out.push(cur.trim());
      cur = "";
    } else cur += c;
  }
  if (cur.trim()) out.push(cur.trim());
  return out;
}

// src/syntax/parser.generated.js
var KEYWORDS = /* @__PURE__ */ new Set([
  "Let",
  "Assume",
  "Theorem",
  "Unset",
  "why",
  "Why",
  "is",
  "in",
  "notin",
  "subset",
  "and",
  "or",
  "not",
  "such",
  "that",
  "st",
  "over",
  "forall",
  "forward",
  "approx",
  "pi",
  "sqrt",
  "exp",
  "ln",
  "sin",
  "cos",
  "tan",
  "abs",
  "round",
  "floor",
  "ceil",
  "union",
  "inter"
]);
var op2 = (o, ...args) => ({ t: "op", op: o, args });
var fold2 = (head, tail) => tail.reduce((l, [o, r]) => op2(o, l, r), head);
function peg$subclass(child, parent) {
  function C() {
    this.constructor = child;
  }
  C.prototype = parent.prototype;
  child.prototype = new C();
}
function peg$SyntaxError(message, expected, found, location) {
  var self = Error.call(this, message);
  if (Object.setPrototypeOf) {
    Object.setPrototypeOf(self, peg$SyntaxError.prototype);
  }
  self.expected = expected;
  self.found = found;
  self.location = location;
  self.name = "SyntaxError";
  return self;
}
peg$subclass(peg$SyntaxError, Error);
function peg$padEnd(str, targetLength, padString) {
  padString = padString || " ";
  if (str.length > targetLength) {
    return str;
  }
  targetLength -= str.length;
  padString += padString.repeat(targetLength);
  return str + padString.slice(0, targetLength);
}
peg$SyntaxError.prototype.format = function(sources2) {
  var str = "Error: " + this.message;
  if (this.location) {
    var src = null;
    var k;
    for (k = 0; k < sources2.length; k++) {
      if (sources2[k].source === this.location.source) {
        src = sources2[k].text.split(/\r\n|\n|\r/g);
        break;
      }
    }
    var s = this.location.start;
    var offset_s = this.location.source && typeof this.location.source.offset === "function" ? this.location.source.offset(s) : s;
    var loc = this.location.source + ":" + offset_s.line + ":" + offset_s.column;
    if (src) {
      var e = this.location.end;
      var filler = peg$padEnd("", offset_s.line.toString().length, " ");
      var line = src[s.line - 1];
      var last = s.line === e.line ? e.column : line.length + 1;
      var hatLen = last - s.column || 1;
      str += "\n --> " + loc + "\n" + filler + " |\n" + offset_s.line + " | " + line + "\n" + filler + " | " + peg$padEnd("", s.column - 1, " ") + peg$padEnd("", hatLen, "^");
    } else {
      str += "\n at " + loc;
    }
  }
  return str;
};
peg$SyntaxError.buildMessage = function(expected, found) {
  var DESCRIBE_EXPECTATION_FNS = {
    literal: function(expectation) {
      return '"' + literalEscape(expectation.text) + '"';
    },
    class: function(expectation) {
      var escapedParts = expectation.parts.map(function(part) {
        return Array.isArray(part) ? classEscape(part[0]) + "-" + classEscape(part[1]) : classEscape(part);
      });
      return "[" + (expectation.inverted ? "^" : "") + escapedParts.join("") + "]";
    },
    any: function() {
      return "any character";
    },
    end: function() {
      return "end of input";
    },
    other: function(expectation) {
      return expectation.description;
    }
  };
  function hex(ch) {
    return ch.charCodeAt(0).toString(16).toUpperCase();
  }
  function literalEscape(s) {
    return s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\0/g, "\\0").replace(/\t/g, "\\t").replace(/\n/g, "\\n").replace(/\r/g, "\\r").replace(/[\x00-\x0F]/g, function(ch) {
      return "\\x0" + hex(ch);
    }).replace(/[\x10-\x1F\x7F-\x9F]/g, function(ch) {
      return "\\x" + hex(ch);
    });
  }
  function classEscape(s) {
    return s.replace(/\\/g, "\\\\").replace(/\]/g, "\\]").replace(/\^/g, "\\^").replace(/-/g, "\\-").replace(/\0/g, "\\0").replace(/\t/g, "\\t").replace(/\n/g, "\\n").replace(/\r/g, "\\r").replace(/[\x00-\x0F]/g, function(ch) {
      return "\\x0" + hex(ch);
    }).replace(/[\x10-\x1F\x7F-\x9F]/g, function(ch) {
      return "\\x" + hex(ch);
    });
  }
  function describeExpectation(expectation) {
    return DESCRIBE_EXPECTATION_FNS[expectation.type](expectation);
  }
  function describeExpected(expected2) {
    var descriptions = expected2.map(describeExpectation);
    var i, j;
    descriptions.sort();
    if (descriptions.length > 0) {
      for (i = 1, j = 1; i < descriptions.length; i++) {
        if (descriptions[i - 1] !== descriptions[i]) {
          descriptions[j] = descriptions[i];
          j++;
        }
      }
      descriptions.length = j;
    }
    switch (descriptions.length) {
      case 1:
        return descriptions[0];
      case 2:
        return descriptions[0] + " or " + descriptions[1];
      default:
        return descriptions.slice(0, -1).join(", ") + ", or " + descriptions[descriptions.length - 1];
    }
  }
  function describeFound(found2) {
    return found2 ? '"' + literalEscape(found2) + '"' : "end of input";
  }
  return "Expected " + describeExpected(expected) + " but " + describeFound(found) + " found.";
};
function peg$parse(input, options) {
  options = options !== void 0 ? options : {};
  var peg$FAILED = {};
  var peg$source = options.grammarSource;
  var peg$startRuleFunctions = { Line: peg$parseLine };
  var peg$startRuleFunction = peg$parseLine;
  var peg$c0 = "#";
  var peg$c1 = "Let";
  var peg$c2 = ":=";
  var peg$c3 = ":";
  var peg$c4 = "such";
  var peg$c5 = "that";
  var peg$c6 = "st";
  var peg$c7 = "Assume";
  var peg$c8 = "Theorem";
  var peg$c9 = "(";
  var peg$c10 = "forward";
  var peg$c11 = ")";
  var peg$c12 = "is";
  var peg$c13 = ",";
  var peg$c14 = "Unset";
  var peg$c15 = "why";
  var peg$c16 = "Why";
  var peg$c17 = "?";
  var peg$c18 = "factor";
  var peg$c19 = "over";
  var peg$c20 = "\u21D2";
  var peg$c21 = "=>";
  var peg$c22 = "\u2228";
  var peg$c23 = "or";
  var peg$c24 = "\u2227";
  var peg$c25 = "and";
  var peg$c26 = "\xAC";
  var peg$c27 = "not";
  var peg$c28 = "\u2209";
  var peg$c29 = "notin";
  var peg$c30 = "subset";
  var peg$c31 = "\u2264";
  var peg$c32 = "<=";
  var peg$c33 = "\u2265";
  var peg$c34 = ">=";
  var peg$c35 = "\u2260";
  var peg$c36 = "!=";
  var peg$c37 = "<";
  var peg$c38 = ">";
  var peg$c39 = "=";
  var peg$c40 = "\u2208";
  var peg$c41 = "in";
  var peg$c42 = "\u2200";
  var peg$c43 = "forall";
  var peg$c44 = "+";
  var peg$c45 = "\u222A";
  var peg$c46 = "union";
  var peg$c47 = "/";
  var peg$c48 = "\u2229";
  var peg$c49 = "inter";
  var peg$c50 = "^";
  var peg$c51 = "\u03C0";
  var peg$c52 = "pi";
  var peg$c53 = "approx";
  var peg$c54 = "\u221A";
  var peg$c55 = "\u{1D4AB}";
  var peg$c56 = "Pow";
  var peg$c57 = "\u{1D4D5}_A";
  var peg$c58 = "App";
  var peg$c59 = "\u{1D4D5}";
  var peg$c60 = "Fun";
  var peg$c61 = "{";
  var peg$c62 = "}";
  var peg$c63 = "\u2192";
  var peg$c64 = "->";
  var peg$c65 = "sqrt";
  var peg$c66 = "exp";
  var peg$c67 = "ln";
  var peg$c68 = "sin";
  var peg$c69 = "cos";
  var peg$c70 = "tan";
  var peg$c71 = "abs";
  var peg$c72 = "round";
  var peg$c73 = "floor";
  var peg$c74 = "ceil";
  var peg$c75 = "\u2115";
  var peg$c76 = "NN";
  var peg$c77 = "\u2124";
  var peg$c78 = "ZZ";
  var peg$c79 = "\u211A";
  var peg$c80 = "QQ";
  var peg$c81 = "\u211D";
  var peg$c82 = "RR";
  var peg$c83 = "\u2102";
  var peg$c84 = "CC";
  var peg$c85 = ".";
  var peg$r0 = /^[^\n]/;
  var peg$r1 = /^[\u2282\u2286]/;
  var peg$r2 = /^[\u2212\-]/;
  var peg$r3 = /^[\\\u2216]/;
  var peg$r4 = /^[*\xB7]/;
  var peg$r5 = /^[\-\u2212]/;
  var peg$r6 = /^[[\]]/;
  var peg$r7 = /^[0-9]/;
  var peg$r8 = /^[a-zA-Z]/;
  var peg$r9 = /^[a-zA-Z0-9_']/;
  var peg$r10 = /^[ \t]/;
  var peg$e0 = peg$literalExpectation("#", false);
  var peg$e1 = peg$classExpectation(["\n"], true, false);
  var peg$e2 = peg$literalExpectation("Let", false);
  var peg$e3 = peg$literalExpectation(":=", false);
  var peg$e4 = peg$literalExpectation(":", false);
  var peg$e5 = peg$literalExpectation("such", false);
  var peg$e6 = peg$literalExpectation("that", false);
  var peg$e7 = peg$literalExpectation("st", false);
  var peg$e8 = peg$literalExpectation("Assume", false);
  var peg$e9 = peg$literalExpectation("Theorem", false);
  var peg$e10 = peg$literalExpectation("(", false);
  var peg$e11 = peg$literalExpectation("forward", false);
  var peg$e12 = peg$literalExpectation(")", false);
  var peg$e13 = peg$literalExpectation("is", false);
  var peg$e14 = peg$literalExpectation(",", false);
  var peg$e15 = peg$literalExpectation("Unset", false);
  var peg$e16 = peg$literalExpectation("why", false);
  var peg$e17 = peg$literalExpectation("Why", false);
  var peg$e18 = peg$literalExpectation("?", false);
  var peg$e19 = peg$literalExpectation("factor", false);
  var peg$e20 = peg$literalExpectation("over", false);
  var peg$e21 = peg$literalExpectation("\u21D2", false);
  var peg$e22 = peg$literalExpectation("=>", false);
  var peg$e23 = peg$literalExpectation("\u2228", false);
  var peg$e24 = peg$literalExpectation("or", false);
  var peg$e25 = peg$literalExpectation("\u2227", false);
  var peg$e26 = peg$literalExpectation("and", false);
  var peg$e27 = peg$literalExpectation("\xAC", false);
  var peg$e28 = peg$literalExpectation("not", false);
  var peg$e29 = peg$literalExpectation("\u2209", false);
  var peg$e30 = peg$literalExpectation("notin", false);
  var peg$e31 = peg$classExpectation(["\u2282", "\u2286"], false, false);
  var peg$e32 = peg$literalExpectation("subset", false);
  var peg$e33 = peg$literalExpectation("\u2264", false);
  var peg$e34 = peg$literalExpectation("<=", false);
  var peg$e35 = peg$literalExpectation("\u2265", false);
  var peg$e36 = peg$literalExpectation(">=", false);
  var peg$e37 = peg$literalExpectation("\u2260", false);
  var peg$e38 = peg$literalExpectation("!=", false);
  var peg$e39 = peg$literalExpectation("<", false);
  var peg$e40 = peg$literalExpectation(">", false);
  var peg$e41 = peg$literalExpectation("=", false);
  var peg$e42 = peg$literalExpectation("\u2208", false);
  var peg$e43 = peg$literalExpectation("in", false);
  var peg$e44 = peg$literalExpectation("\u2200", false);
  var peg$e45 = peg$literalExpectation("forall", false);
  var peg$e46 = peg$literalExpectation("+", false);
  var peg$e47 = peg$classExpectation(["\u2212", "-"], false, false);
  var peg$e48 = peg$literalExpectation("\u222A", false);
  var peg$e49 = peg$literalExpectation("union", false);
  var peg$e50 = peg$classExpectation(["\\", "\u2216"], false, false);
  var peg$e51 = peg$classExpectation(["*", "\xB7"], false, false);
  var peg$e52 = peg$literalExpectation("/", false);
  var peg$e53 = peg$literalExpectation("\u2229", false);
  var peg$e54 = peg$literalExpectation("inter", false);
  var peg$e55 = peg$classExpectation(["-", "\u2212"], false, false);
  var peg$e56 = peg$literalExpectation("^", false);
  var peg$e57 = peg$literalExpectation("\u03C0", false);
  var peg$e58 = peg$literalExpectation("pi", false);
  var peg$e59 = peg$literalExpectation("approx", false);
  var peg$e60 = peg$literalExpectation("\u221A", false);
  var peg$e61 = peg$literalExpectation("\u{1D4AB}", false);
  var peg$e62 = peg$literalExpectation("Pow", false);
  var peg$e63 = peg$literalExpectation("\u{1D4D5}_A", false);
  var peg$e64 = peg$literalExpectation("App", false);
  var peg$e65 = peg$literalExpectation("\u{1D4D5}", false);
  var peg$e66 = peg$literalExpectation("Fun", false);
  var peg$e67 = peg$literalExpectation("{", false);
  var peg$e68 = peg$literalExpectation("}", false);
  var peg$e69 = peg$literalExpectation("\u2192", false);
  var peg$e70 = peg$literalExpectation("->", false);
  var peg$e71 = peg$literalExpectation("sqrt", false);
  var peg$e72 = peg$literalExpectation("exp", false);
  var peg$e73 = peg$literalExpectation("ln", false);
  var peg$e74 = peg$literalExpectation("sin", false);
  var peg$e75 = peg$literalExpectation("cos", false);
  var peg$e76 = peg$literalExpectation("tan", false);
  var peg$e77 = peg$literalExpectation("abs", false);
  var peg$e78 = peg$literalExpectation("round", false);
  var peg$e79 = peg$literalExpectation("floor", false);
  var peg$e80 = peg$literalExpectation("ceil", false);
  var peg$e81 = peg$classExpectation(["[", "]"], false, false);
  var peg$e82 = peg$literalExpectation("\u2115", false);
  var peg$e83 = peg$literalExpectation("NN", false);
  var peg$e84 = peg$literalExpectation("\u2124", false);
  var peg$e85 = peg$literalExpectation("ZZ", false);
  var peg$e86 = peg$literalExpectation("\u211A", false);
  var peg$e87 = peg$literalExpectation("QQ", false);
  var peg$e88 = peg$literalExpectation("\u211D", false);
  var peg$e89 = peg$literalExpectation("RR", false);
  var peg$e90 = peg$literalExpectation("\u2102", false);
  var peg$e91 = peg$literalExpectation("CC", false);
  var peg$e92 = peg$classExpectation([["0", "9"]], false, false);
  var peg$e93 = peg$literalExpectation(".", false);
  var peg$e94 = peg$classExpectation([["a", "z"], ["A", "Z"]], false, false);
  var peg$e95 = peg$classExpectation([["a", "z"], ["A", "Z"], ["0", "9"], "_", "'"], false, false);
  var peg$e96 = peg$classExpectation([" ", "	"], false, false);
  var peg$f0 = function(s) {
    return s ?? { kind: "empty" };
  };
  var peg$f1 = function(name, value) {
    return { kind: "let-def", name, value };
  };
  var peg$f2 = function(name, sort) {
    return { kind: "let-sort", name, sort };
  };
  var peg$f3 = function(names, set, cond) {
    return { kind: "let-in", names, set, cond: cond ?? null };
  };
  var peg$f4 = function(prop) {
    return { kind: "assume", prop };
  };
  var peg$f5 = function(name, fwd, vars, body) {
    return { kind: "theorem", name, forward: fwd !== null, vars, body };
  };
  var peg$f6 = function(name) {
    return { kind: "unset", name };
  };
  var peg$f7 = function(prop) {
    return { kind: "why", prop };
  };
  var peg$f8 = function(expr, field) {
    return { kind: "factor", expr, field: field.name };
  };
  var peg$f9 = function(prop) {
    return { kind: "query", prop };
  };
  var peg$f10 = function(expr) {
    return { kind: "eval", expr };
  };
  var peg$f11 = function(l, r) {
    return r ? op2("implies", l, r) : l;
  };
  var peg$f12 = function(h, r) {
    return ["or", r];
  };
  var peg$f13 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f14 = function(h, r) {
    return ["and", r];
  };
  var peg$f15 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f16 = function(p) {
    return op2("not", p);
  };
  var peg$f17 = function(p) {
    return p;
  };
  var peg$f18 = function(l, o, r) {
    return op2(o, l, r);
  };
  var peg$f19 = function(t, p) {
    return op2("is:" + p, t);
  };
  var peg$f20 = function() {
    return "notin";
  };
  var peg$f21 = function() {
    return "in";
  };
  var peg$f22 = function() {
    return "subset";
  };
  var peg$f23 = function() {
    return "le";
  };
  var peg$f24 = function() {
    return "ge";
  };
  var peg$f25 = function() {
    return "neq";
  };
  var peg$f26 = function() {
    return "lt";
  };
  var peg$f27 = function() {
    return "gt";
  };
  var peg$f28 = function() {
    return "eq";
  };
  var peg$f29 = function(h, o, r) {
    return [o, r];
  };
  var peg$f30 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f31 = function() {
    return "add";
  };
  var peg$f32 = function() {
    return "sub";
  };
  var peg$f33 = function() {
    return "union";
  };
  var peg$f34 = function() {
    return "setminus";
  };
  var peg$f35 = function(h, o, r) {
    return [o, r];
  };
  var peg$f36 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f37 = function() {
    return "mul";
  };
  var peg$f38 = function() {
    return "div";
  };
  var peg$f39 = function() {
    return "inter";
  };
  var peg$f40 = function(u) {
    return op2("neg", u);
  };
  var peg$f41 = function(b, e) {
    return op2("pow", b, e);
  };
  var peg$f42 = function(head, calls) {
    return calls.reduce((f, args) => op2("apply", f, ...args), head);
  };
  var peg$f43 = function() {
    return op2("pi");
  };
  var peg$f44 = function(name, a) {
    return op2("fn:" + name, a);
  };
  var peg$f45 = function(name, a, places) {
    return op2("fn:" + name, a, places ?? { t: "num", p: 0n, q: 1n });
  };
  var peg$f46 = function(a, digits) {
    return op2("fn:approx", a, digits ?? { t: "num", p: 10n, q: 1n });
  };
  var peg$f47 = function(a) {
    return op2("fn:sqrt", a);
  };
  var peg$f48 = function(e) {
    return op2("Pow", e);
  };
  var peg$f49 = function(a, b) {
    return op2("FA", a, b);
  };
  var peg$f50 = function(a, b) {
    return op2("Fun", a, b);
  };
  var peg$f51 = function(items) {
    return op2("finite", ...items ?? []);
  };
  var peg$f52 = function(t) {
    return t;
  };
  var peg$f53 = function(name) {
    return { t: "sym", name };
  };
  var peg$f54 = function(name) {
    return name;
  };
  var peg$f55 = function(name) {
    return name;
  };
  var peg$f56 = function(o, a, b, c) {
    const kind = (o === "[" ? "c" : "o") + (c === "]" ? "c" : "o");
    return op2("i" + kind, a, b);
  };
  var peg$f57 = function() {
    return { t: "set", name: "N" };
  };
  var peg$f58 = function() {
    return { t: "set", name: "Z" };
  };
  var peg$f59 = function() {
    return { t: "set", name: "Q" };
  };
  var peg$f60 = function() {
    return { t: "set", name: "R" };
  };
  var peg$f61 = function() {
    return { t: "set", name: "C" };
  };
  var peg$f62 = function(i, f) {
    return f === null ? { t: "num", p: BigInt(i), q: 1n } : { t: "num", p: BigInt(i + f), q: 10n ** BigInt(f.length) };
  };
  var peg$f63 = function(h, t) {
    return [h, ...t];
  };
  var peg$f64 = function(h, t) {
    return [h, ...t];
  };
  var peg$f65 = function(name) {
    return KEYWORDS.has(name);
  };
  var peg$f66 = function(name) {
    return name;
  };
  var peg$currPos = options.peg$currPos | 0;
  var peg$savedPos = peg$currPos;
  var peg$posDetailsCache = [{ line: 1, column: 1 }];
  var peg$maxFailPos = peg$currPos;
  var peg$maxFailExpected = options.peg$maxFailExpected || [];
  var peg$silentFails = options.peg$silentFails | 0;
  var peg$result;
  if (options.startRule) {
    if (!(options.startRule in peg$startRuleFunctions)) {
      throw new Error(`Can't start parsing from rule "` + options.startRule + '".');
    }
    peg$startRuleFunction = peg$startRuleFunctions[options.startRule];
  }
  function text() {
    return input.substring(peg$savedPos, peg$currPos);
  }
  function offset() {
    return peg$savedPos;
  }
  function range() {
    return {
      source: peg$source,
      start: peg$savedPos,
      end: peg$currPos
    };
  }
  function location() {
    return peg$computeLocation(peg$savedPos, peg$currPos);
  }
  function expected(description, location2) {
    location2 = location2 !== void 0 ? location2 : peg$computeLocation(peg$savedPos, peg$currPos);
    throw peg$buildStructuredError(
      [peg$otherExpectation(description)],
      input.substring(peg$savedPos, peg$currPos),
      location2
    );
  }
  function error(message, location2) {
    location2 = location2 !== void 0 ? location2 : peg$computeLocation(peg$savedPos, peg$currPos);
    throw peg$buildSimpleError(message, location2);
  }
  function peg$literalExpectation(text2, ignoreCase) {
    return { type: "literal", text: text2, ignoreCase };
  }
  function peg$classExpectation(parts, inverted, ignoreCase) {
    return { type: "class", parts, inverted, ignoreCase };
  }
  function peg$anyExpectation() {
    return { type: "any" };
  }
  function peg$endExpectation() {
    return { type: "end" };
  }
  function peg$otherExpectation(description) {
    return { type: "other", description };
  }
  function peg$computePosDetails(pos) {
    var details = peg$posDetailsCache[pos];
    var p;
    if (details) {
      return details;
    } else {
      if (pos >= peg$posDetailsCache.length) {
        p = peg$posDetailsCache.length - 1;
      } else {
        p = pos;
        while (!peg$posDetailsCache[--p]) {
        }
      }
      details = peg$posDetailsCache[p];
      details = {
        line: details.line,
        column: details.column
      };
      while (p < pos) {
        if (input.charCodeAt(p) === 10) {
          details.line++;
          details.column = 1;
        } else {
          details.column++;
        }
        p++;
      }
      peg$posDetailsCache[pos] = details;
      return details;
    }
  }
  function peg$computeLocation(startPos, endPos, offset2) {
    var startPosDetails = peg$computePosDetails(startPos);
    var endPosDetails = peg$computePosDetails(endPos);
    var res = {
      source: peg$source,
      start: {
        offset: startPos,
        line: startPosDetails.line,
        column: startPosDetails.column
      },
      end: {
        offset: endPos,
        line: endPosDetails.line,
        column: endPosDetails.column
      }
    };
    if (offset2 && peg$source && typeof peg$source.offset === "function") {
      res.start = peg$source.offset(res.start);
      res.end = peg$source.offset(res.end);
    }
    return res;
  }
  function peg$fail(expected2) {
    if (peg$currPos < peg$maxFailPos) {
      return;
    }
    if (peg$currPos > peg$maxFailPos) {
      peg$maxFailPos = peg$currPos;
      peg$maxFailExpected = [];
    }
    peg$maxFailExpected.push(expected2);
  }
  function peg$buildSimpleError(message, location2) {
    return new peg$SyntaxError(message, null, null, location2);
  }
  function peg$buildStructuredError(expected2, found, location2) {
    return new peg$SyntaxError(
      peg$SyntaxError.buildMessage(expected2, found),
      expected2,
      found,
      location2
    );
  }
  function peg$parseLine() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    s1 = peg$parse_();
    s2 = peg$parseStatement();
    if (s2 === peg$FAILED) {
      s2 = null;
    }
    s3 = peg$parse_();
    s4 = peg$parseComment();
    if (s4 === peg$FAILED) {
      s4 = null;
    }
    s5 = peg$parse_();
    peg$savedPos = s0;
    s0 = peg$f0(s2);
    return s0;
  }
  function peg$parseComment() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 35) {
      s1 = peg$c0;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e0);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = input.charAt(peg$currPos);
      if (peg$r0.test(s3)) {
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e1);
        }
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = input.charAt(peg$currPos);
        if (peg$r0.test(s3)) {
          peg$currPos++;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e1);
          }
        }
      }
      s1 = [s1, s2];
      s0 = s1;
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseStatement() {
    var s0;
    s0 = peg$parseLetStatement();
    if (s0 === peg$FAILED) {
      s0 = peg$parseAssumeStatement();
      if (s0 === peg$FAILED) {
        s0 = peg$parseTheoremStatement();
        if (s0 === peg$FAILED) {
          s0 = peg$parseUnsetStatement();
          if (s0 === peg$FAILED) {
            s0 = peg$parseWhyStatement();
            if (s0 === peg$FAILED) {
              s0 = peg$parseFactorStatement();
              if (s0 === peg$FAILED) {
                s0 = peg$parseQuery();
                if (s0 === peg$FAILED) {
                  s0 = peg$parseEvaluate();
                }
              }
            }
          }
        }
      }
    }
    return s0;
  }
  function peg$parseLetStatement() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 3) === peg$c1) {
      s1 = peg$c1;
      peg$currPos += 3;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e2);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseIdent();
        if (s3 !== peg$FAILED) {
          s4 = peg$parse_();
          if (input.substr(peg$currPos, 2) === peg$c2) {
            s5 = peg$c2;
            peg$currPos += 2;
          } else {
            s5 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e3);
            }
          }
          if (s5 !== peg$FAILED) {
            s6 = peg$parse_();
            s7 = peg$parseAdditive();
            if (s7 !== peg$FAILED) {
              peg$savedPos = s0;
              s0 = peg$f1(s3, s7);
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.substr(peg$currPos, 3) === peg$c1) {
        s1 = peg$c1;
        peg$currPos += 3;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e2);
        }
      }
      if (s1 !== peg$FAILED) {
        s2 = peg$parse__();
        if (s2 !== peg$FAILED) {
          s3 = peg$parseIdent();
          if (s3 !== peg$FAILED) {
            s4 = peg$parse_();
            if (input.charCodeAt(peg$currPos) === 58) {
              s5 = peg$c3;
              peg$currPos++;
            } else {
              s5 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e4);
              }
            }
            if (s5 !== peg$FAILED) {
              s6 = peg$parse_();
              s7 = peg$parseIdent();
              if (s7 !== peg$FAILED) {
                peg$savedPos = s0;
                s0 = peg$f2(s3, s7);
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.substr(peg$currPos, 3) === peg$c1) {
          s1 = peg$c1;
          peg$currPos += 3;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e2);
          }
        }
        if (s1 !== peg$FAILED) {
          s2 = peg$parse__();
          if (s2 !== peg$FAILED) {
            s3 = peg$parseIdentList();
            if (s3 !== peg$FAILED) {
              s4 = peg$parse_();
              s5 = peg$parseIn();
              if (s5 !== peg$FAILED) {
                s6 = peg$parse_();
                s7 = peg$parseAdditive();
                if (s7 !== peg$FAILED) {
                  s8 = peg$currPos;
                  s9 = peg$parse_();
                  s10 = peg$parseSuchThat();
                  if (s10 !== peg$FAILED) {
                    s11 = peg$parse_();
                    s12 = peg$parseImplies();
                    if (s12 !== peg$FAILED) {
                      s8 = s12;
                    } else {
                      peg$currPos = s8;
                      s8 = peg$FAILED;
                    }
                  } else {
                    peg$currPos = s8;
                    s8 = peg$FAILED;
                  }
                  if (s8 === peg$FAILED) {
                    s8 = null;
                  }
                  peg$savedPos = s0;
                  s0 = peg$f3(s3, s7, s8);
                } else {
                  peg$currPos = s0;
                  s0 = peg$FAILED;
                }
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      }
    }
    return s0;
  }
  function peg$parseSuchThat() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 4) === peg$c4) {
      s1 = peg$c4;
      peg$currPos += 4;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e5);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        if (input.substr(peg$currPos, 4) === peg$c5) {
          s3 = peg$c5;
          peg$currPos += 4;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e6);
          }
        }
        if (s3 !== peg$FAILED) {
          s4 = peg$currPos;
          peg$silentFails++;
          s5 = peg$parseIdentChar();
          peg$silentFails--;
          if (s5 === peg$FAILED) {
            s4 = void 0;
          } else {
            peg$currPos = s4;
            s4 = peg$FAILED;
          }
          if (s4 !== peg$FAILED) {
            s1 = [s1, s2, s3, s4];
            s0 = s1;
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.substr(peg$currPos, 2) === peg$c6) {
        s1 = peg$c6;
        peg$currPos += 2;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e7);
        }
      }
      if (s1 !== peg$FAILED) {
        s2 = peg$currPos;
        peg$silentFails++;
        s3 = peg$parseIdentChar();
        peg$silentFails--;
        if (s3 === peg$FAILED) {
          s2 = void 0;
        } else {
          peg$currPos = s2;
          s2 = peg$FAILED;
        }
        if (s2 !== peg$FAILED) {
          s1 = [s1, s2];
          s0 = s1;
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    }
    return s0;
  }
  function peg$parseAssumeStatement() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 6) === peg$c7) {
      s1 = peg$c7;
      peg$currPos += 6;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e8);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseImplies();
        if (s3 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f4(s3);
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseTheoremStatement() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 7) === peg$c8) {
      s1 = peg$c8;
      peg$currPos += 7;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e9);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseIdent();
        if (s3 !== peg$FAILED) {
          s4 = peg$parse_();
          s5 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 40) {
            s6 = peg$c9;
            peg$currPos++;
          } else {
            s6 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e10);
            }
          }
          if (s6 !== peg$FAILED) {
            s7 = peg$parse_();
            if (input.substr(peg$currPos, 7) === peg$c10) {
              s8 = peg$c10;
              peg$currPos += 7;
            } else {
              s8 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e11);
              }
            }
            if (s8 !== peg$FAILED) {
              s9 = peg$parse_();
              if (input.charCodeAt(peg$currPos) === 41) {
                s10 = peg$c11;
                peg$currPos++;
              } else {
                s10 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e12);
                }
              }
              if (s10 !== peg$FAILED) {
                s6 = [s6, s7, s8, s9, s10];
                s5 = s6;
              } else {
                peg$currPos = s5;
                s5 = peg$FAILED;
              }
            } else {
              peg$currPos = s5;
              s5 = peg$FAILED;
            }
          } else {
            peg$currPos = s5;
            s5 = peg$FAILED;
          }
          if (s5 === peg$FAILED) {
            s5 = null;
          }
          s6 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 58) {
            s7 = peg$c3;
            peg$currPos++;
          } else {
            s7 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e4);
            }
          }
          if (s7 !== peg$FAILED) {
            s8 = peg$parse_();
            s9 = peg$parseForall();
            if (s9 !== peg$FAILED) {
              s10 = peg$parse_();
              s11 = peg$parseTheoremVars();
              if (s11 !== peg$FAILED) {
                s12 = peg$parseImplies();
                if (s12 !== peg$FAILED) {
                  peg$savedPos = s0;
                  s0 = peg$f5(s3, s5, s11, s12);
                } else {
                  peg$currPos = s0;
                  s0 = peg$FAILED;
                }
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseTheoremVars() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9;
    s0 = [];
    s1 = peg$currPos;
    s2 = peg$parseIdent();
    if (s2 !== peg$FAILED) {
      s3 = peg$currPos;
      peg$silentFails++;
      s4 = peg$currPos;
      s5 = peg$parse_();
      s6 = peg$parseRelOp();
      if (s6 === peg$FAILED) {
        s6 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c12) {
          s7 = peg$c12;
          peg$currPos += 2;
        } else {
          s7 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e13);
          }
        }
        if (s7 !== peg$FAILED) {
          s8 = peg$currPos;
          peg$silentFails++;
          s9 = peg$parseIdentChar();
          peg$silentFails--;
          if (s9 === peg$FAILED) {
            s8 = void 0;
          } else {
            peg$currPos = s8;
            s8 = peg$FAILED;
          }
          if (s8 !== peg$FAILED) {
            s7 = [s7, s8];
            s6 = s7;
          } else {
            peg$currPos = s6;
            s6 = peg$FAILED;
          }
        } else {
          peg$currPos = s6;
          s6 = peg$FAILED;
        }
        if (s6 === peg$FAILED) {
          if (input.charCodeAt(peg$currPos) === 40) {
            s6 = peg$c9;
            peg$currPos++;
          } else {
            s6 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e10);
            }
          }
        }
      }
      if (s6 !== peg$FAILED) {
        s5 = [s5, s6];
        s4 = s5;
      } else {
        peg$currPos = s4;
        s4 = peg$FAILED;
      }
      peg$silentFails--;
      if (s4 === peg$FAILED) {
        s3 = void 0;
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 44) {
          s5 = peg$c13;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e14);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s1 = s2;
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      } else {
        peg$currPos = s1;
        s1 = peg$FAILED;
      }
    } else {
      peg$currPos = s1;
      s1 = peg$FAILED;
    }
    if (s1 !== peg$FAILED) {
      while (s1 !== peg$FAILED) {
        s0.push(s1);
        s1 = peg$currPos;
        s2 = peg$parseIdent();
        if (s2 !== peg$FAILED) {
          s3 = peg$currPos;
          peg$silentFails++;
          s4 = peg$currPos;
          s5 = peg$parse_();
          s6 = peg$parseRelOp();
          if (s6 === peg$FAILED) {
            s6 = peg$currPos;
            if (input.substr(peg$currPos, 2) === peg$c12) {
              s7 = peg$c12;
              peg$currPos += 2;
            } else {
              s7 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e13);
              }
            }
            if (s7 !== peg$FAILED) {
              s8 = peg$currPos;
              peg$silentFails++;
              s9 = peg$parseIdentChar();
              peg$silentFails--;
              if (s9 === peg$FAILED) {
                s8 = void 0;
              } else {
                peg$currPos = s8;
                s8 = peg$FAILED;
              }
              if (s8 !== peg$FAILED) {
                s7 = [s7, s8];
                s6 = s7;
              } else {
                peg$currPos = s6;
                s6 = peg$FAILED;
              }
            } else {
              peg$currPos = s6;
              s6 = peg$FAILED;
            }
            if (s6 === peg$FAILED) {
              if (input.charCodeAt(peg$currPos) === 40) {
                s6 = peg$c9;
                peg$currPos++;
              } else {
                s6 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e10);
                }
              }
            }
          }
          if (s6 !== peg$FAILED) {
            s5 = [s5, s6];
            s4 = s5;
          } else {
            peg$currPos = s4;
            s4 = peg$FAILED;
          }
          peg$silentFails--;
          if (s4 === peg$FAILED) {
            s3 = void 0;
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
          if (s3 !== peg$FAILED) {
            s4 = peg$parse_();
            if (input.charCodeAt(peg$currPos) === 44) {
              s5 = peg$c13;
              peg$currPos++;
            } else {
              s5 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e14);
              }
            }
            if (s5 !== peg$FAILED) {
              s6 = peg$parse_();
              s1 = s2;
            } else {
              peg$currPos = s1;
              s1 = peg$FAILED;
            }
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      }
    } else {
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseUnsetStatement() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 5) === peg$c14) {
      s1 = peg$c14;
      peg$currPos += 5;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e15);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseIdent();
        if (s3 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f6(s3);
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseWhyStatement() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 3) === peg$c15) {
      s1 = peg$c15;
      peg$currPos += 3;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e16);
      }
    }
    if (s1 === peg$FAILED) {
      if (input.substr(peg$currPos, 3) === peg$c16) {
        s1 = peg$c16;
        peg$currPos += 3;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e17);
        }
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseImplies();
        if (s3 !== peg$FAILED) {
          s4 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 63) {
            s5 = peg$c17;
            peg$currPos++;
          } else {
            s5 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e18);
            }
          }
          if (s5 === peg$FAILED) {
            s5 = null;
          }
          peg$savedPos = s0;
          s0 = peg$f7(s3);
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseFactorStatement() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 6) === peg$c18) {
      s1 = peg$c18;
      peg$currPos += 6;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e19);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 40) {
        s3 = peg$c9;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e10);
        }
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        s5 = peg$parseAdditive();
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 41) {
            s7 = peg$c11;
            peg$currPos++;
          } else {
            s7 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e12);
            }
          }
          if (s7 !== peg$FAILED) {
            s8 = peg$parse__();
            if (s8 !== peg$FAILED) {
              if (input.substr(peg$currPos, 4) === peg$c19) {
                s9 = peg$c19;
                peg$currPos += 4;
              } else {
                s9 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e20);
                }
              }
              if (s9 !== peg$FAILED) {
                s10 = peg$parse__();
                if (s10 !== peg$FAILED) {
                  s11 = peg$parseSetConst();
                  if (s11 !== peg$FAILED) {
                    peg$savedPos = s0;
                    s0 = peg$f8(s5, s11);
                  } else {
                    peg$currPos = s0;
                    s0 = peg$FAILED;
                  }
                } else {
                  peg$currPos = s0;
                  s0 = peg$FAILED;
                }
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseQuery() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = peg$parseImplies();
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 63) {
        s3 = peg$c17;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e18);
        }
      }
      if (s3 === peg$FAILED) {
        s3 = null;
      }
      peg$savedPos = s0;
      s0 = peg$f9(s1);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseEvaluate() {
    var s0, s1;
    s0 = peg$currPos;
    s1 = peg$parseAdditive();
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f10(s1);
    }
    s0 = s1;
    return s0;
  }
  function peg$parseImplies() {
    var s0, s1, s2, s3, s4, s5, s6;
    s0 = peg$currPos;
    s1 = peg$parseOr();
    if (s1 !== peg$FAILED) {
      s2 = peg$currPos;
      s3 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 8658) {
        s4 = peg$c20;
        peg$currPos++;
      } else {
        s4 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e21);
        }
      }
      if (s4 === peg$FAILED) {
        if (input.substr(peg$currPos, 2) === peg$c21) {
          s4 = peg$c21;
          peg$currPos += 2;
        } else {
          s4 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e22);
          }
        }
      }
      if (s4 !== peg$FAILED) {
        s5 = peg$parse_();
        s6 = peg$parseImplies();
        if (s6 !== peg$FAILED) {
          s2 = s6;
        } else {
          peg$currPos = s2;
          s2 = peg$FAILED;
        }
      } else {
        peg$currPos = s2;
        s2 = peg$FAILED;
      }
      if (s2 === peg$FAILED) {
        s2 = null;
      }
      peg$savedPos = s0;
      s0 = peg$f11(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseOr() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8;
    s0 = peg$currPos;
    s1 = peg$parseAnd();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 8744) {
        s5 = peg$c22;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e23);
        }
      }
      if (s5 === peg$FAILED) {
        s5 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c23) {
          s6 = peg$c23;
          peg$currPos += 2;
        } else {
          s6 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e24);
          }
        }
        if (s6 !== peg$FAILED) {
          s7 = peg$currPos;
          peg$silentFails++;
          s8 = peg$parseIdentChar();
          peg$silentFails--;
          if (s8 === peg$FAILED) {
            s7 = void 0;
          } else {
            peg$currPos = s7;
            s7 = peg$FAILED;
          }
          if (s7 !== peg$FAILED) {
            s6 = [s6, s7];
            s5 = s6;
          } else {
            peg$currPos = s5;
            s5 = peg$FAILED;
          }
        } else {
          peg$currPos = s5;
          s5 = peg$FAILED;
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseAnd();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f12(s1, s7);
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 8744) {
          s5 = peg$c22;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e23);
          }
        }
        if (s5 === peg$FAILED) {
          s5 = peg$currPos;
          if (input.substr(peg$currPos, 2) === peg$c23) {
            s6 = peg$c23;
            peg$currPos += 2;
          } else {
            s6 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e24);
            }
          }
          if (s6 !== peg$FAILED) {
            s7 = peg$currPos;
            peg$silentFails++;
            s8 = peg$parseIdentChar();
            peg$silentFails--;
            if (s8 === peg$FAILED) {
              s7 = void 0;
            } else {
              peg$currPos = s7;
              s7 = peg$FAILED;
            }
            if (s7 !== peg$FAILED) {
              s6 = [s6, s7];
              s5 = s6;
            } else {
              peg$currPos = s5;
              s5 = peg$FAILED;
            }
          } else {
            peg$currPos = s5;
            s5 = peg$FAILED;
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseAnd();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f12(s1, s7);
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f13(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseAnd() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8;
    s0 = peg$currPos;
    s1 = peg$parseNot();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 8743) {
        s5 = peg$c24;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e25);
        }
      }
      if (s5 === peg$FAILED) {
        s5 = peg$currPos;
        if (input.substr(peg$currPos, 3) === peg$c25) {
          s6 = peg$c25;
          peg$currPos += 3;
        } else {
          s6 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e26);
          }
        }
        if (s6 !== peg$FAILED) {
          s7 = peg$currPos;
          peg$silentFails++;
          s8 = peg$parseIdentChar();
          peg$silentFails--;
          if (s8 === peg$FAILED) {
            s7 = void 0;
          } else {
            peg$currPos = s7;
            s7 = peg$FAILED;
          }
          if (s7 !== peg$FAILED) {
            s6 = [s6, s7];
            s5 = s6;
          } else {
            peg$currPos = s5;
            s5 = peg$FAILED;
          }
        } else {
          peg$currPos = s5;
          s5 = peg$FAILED;
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseNot();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f14(s1, s7);
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 8743) {
          s5 = peg$c24;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e25);
          }
        }
        if (s5 === peg$FAILED) {
          s5 = peg$currPos;
          if (input.substr(peg$currPos, 3) === peg$c25) {
            s6 = peg$c25;
            peg$currPos += 3;
          } else {
            s6 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e26);
            }
          }
          if (s6 !== peg$FAILED) {
            s7 = peg$currPos;
            peg$silentFails++;
            s8 = peg$parseIdentChar();
            peg$silentFails--;
            if (s8 === peg$FAILED) {
              s7 = void 0;
            } else {
              peg$currPos = s7;
              s7 = peg$FAILED;
            }
            if (s7 !== peg$FAILED) {
              s6 = [s6, s7];
              s5 = s6;
            } else {
              peg$currPos = s5;
              s5 = peg$FAILED;
            }
          } else {
            peg$currPos = s5;
            s5 = peg$FAILED;
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseNot();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f14(s1, s7);
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f15(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseNot() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 172) {
      s1 = peg$c26;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e27);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 3) === peg$c27) {
        s2 = peg$c27;
        peg$currPos += 3;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e28);
        }
      }
      if (s2 !== peg$FAILED) {
        s3 = peg$currPos;
        peg$silentFails++;
        s4 = peg$parseIdentChar();
        peg$silentFails--;
        if (s4 === peg$FAILED) {
          s3 = void 0;
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
        if (s3 !== peg$FAILED) {
          s2 = [s2, s3];
          s1 = s2;
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      } else {
        peg$currPos = s1;
        s1 = peg$FAILED;
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseNot();
      if (s3 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f16(s3);
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$parseAtom();
    }
    return s0;
  }
  function peg$parseAtom() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 40) {
      s1 = peg$c9;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e10);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseImplies();
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 41) {
          s5 = peg$c11;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e12);
          }
        }
        if (s5 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f17(s3);
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$parseRelation();
    }
    return s0;
  }
  function peg$parseRelation() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    s1 = peg$parseAdditive();
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseRelOp();
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        s5 = peg$parseAdditive();
        if (s5 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f18(s1, s3, s5);
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      s1 = peg$parseAdditive();
      if (s1 !== peg$FAILED) {
        s2 = peg$parse__();
        if (s2 !== peg$FAILED) {
          if (input.substr(peg$currPos, 2) === peg$c12) {
            s3 = peg$c12;
            peg$currPos += 2;
          } else {
            s3 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e13);
            }
          }
          if (s3 !== peg$FAILED) {
            s4 = peg$parse__();
            if (s4 !== peg$FAILED) {
              s5 = peg$parseIdent();
              if (s5 !== peg$FAILED) {
                peg$savedPos = s0;
                s0 = peg$f19(s1, s5);
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    }
    return s0;
  }
  function peg$parseRelOp() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 8713) {
      s1 = peg$c28;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e29);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 5) === peg$c29) {
        s2 = peg$c29;
        peg$currPos += 5;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e30);
        }
      }
      if (s2 !== peg$FAILED) {
        s3 = peg$currPos;
        peg$silentFails++;
        s4 = peg$parseIdentChar();
        peg$silentFails--;
        if (s4 === peg$FAILED) {
          s3 = void 0;
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
        if (s3 !== peg$FAILED) {
          s2 = [s2, s3];
          s1 = s2;
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      } else {
        peg$currPos = s1;
        s1 = peg$FAILED;
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f20();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      s1 = peg$parseIn();
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f21();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        s1 = input.charAt(peg$currPos);
        if (peg$r1.test(s1)) {
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e31);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 6) === peg$c30) {
            s2 = peg$c30;
            peg$currPos += 6;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e32);
            }
          }
          if (s2 !== peg$FAILED) {
            s3 = peg$currPos;
            peg$silentFails++;
            s4 = peg$parseIdentChar();
            peg$silentFails--;
            if (s4 === peg$FAILED) {
              s3 = void 0;
            } else {
              peg$currPos = s3;
              s3 = peg$FAILED;
            }
            if (s3 !== peg$FAILED) {
              s2 = [s2, s3];
              s1 = s2;
            } else {
              peg$currPos = s1;
              s1 = peg$FAILED;
            }
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        }
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f22();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 8804) {
            s1 = peg$c31;
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e33);
            }
          }
          if (s1 === peg$FAILED) {
            if (input.substr(peg$currPos, 2) === peg$c32) {
              s1 = peg$c32;
              peg$currPos += 2;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e34);
              }
            }
          }
          if (s1 !== peg$FAILED) {
            peg$savedPos = s0;
            s1 = peg$f23();
          }
          s0 = s1;
          if (s0 === peg$FAILED) {
            s0 = peg$currPos;
            if (input.charCodeAt(peg$currPos) === 8805) {
              s1 = peg$c33;
              peg$currPos++;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e35);
              }
            }
            if (s1 === peg$FAILED) {
              if (input.substr(peg$currPos, 2) === peg$c34) {
                s1 = peg$c34;
                peg$currPos += 2;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e36);
                }
              }
            }
            if (s1 !== peg$FAILED) {
              peg$savedPos = s0;
              s1 = peg$f24();
            }
            s0 = s1;
            if (s0 === peg$FAILED) {
              s0 = peg$currPos;
              if (input.charCodeAt(peg$currPos) === 8800) {
                s1 = peg$c35;
                peg$currPos++;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e37);
                }
              }
              if (s1 === peg$FAILED) {
                if (input.substr(peg$currPos, 2) === peg$c36) {
                  s1 = peg$c36;
                  peg$currPos += 2;
                } else {
                  s1 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e38);
                  }
                }
              }
              if (s1 !== peg$FAILED) {
                peg$savedPos = s0;
                s1 = peg$f25();
              }
              s0 = s1;
              if (s0 === peg$FAILED) {
                s0 = peg$currPos;
                if (input.charCodeAt(peg$currPos) === 60) {
                  s1 = peg$c37;
                  peg$currPos++;
                } else {
                  s1 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e39);
                  }
                }
                if (s1 !== peg$FAILED) {
                  peg$savedPos = s0;
                  s1 = peg$f26();
                }
                s0 = s1;
                if (s0 === peg$FAILED) {
                  s0 = peg$currPos;
                  if (input.charCodeAt(peg$currPos) === 62) {
                    s1 = peg$c38;
                    peg$currPos++;
                  } else {
                    s1 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e40);
                    }
                  }
                  if (s1 !== peg$FAILED) {
                    peg$savedPos = s0;
                    s1 = peg$f27();
                  }
                  s0 = s1;
                  if (s0 === peg$FAILED) {
                    s0 = peg$currPos;
                    if (input.charCodeAt(peg$currPos) === 61) {
                      s1 = peg$c39;
                      peg$currPos++;
                    } else {
                      s1 = peg$FAILED;
                      if (peg$silentFails === 0) {
                        peg$fail(peg$e41);
                      }
                    }
                    if (s1 !== peg$FAILED) {
                      s2 = peg$currPos;
                      peg$silentFails++;
                      if (input.charCodeAt(peg$currPos) === 62) {
                        s3 = peg$c38;
                        peg$currPos++;
                      } else {
                        s3 = peg$FAILED;
                        if (peg$silentFails === 0) {
                          peg$fail(peg$e40);
                        }
                      }
                      peg$silentFails--;
                      if (s3 === peg$FAILED) {
                        s2 = void 0;
                      } else {
                        peg$currPos = s2;
                        s2 = peg$FAILED;
                      }
                      if (s2 !== peg$FAILED) {
                        peg$savedPos = s0;
                        s0 = peg$f28();
                      } else {
                        peg$currPos = s0;
                        s0 = peg$FAILED;
                      }
                    } else {
                      peg$currPos = s0;
                      s0 = peg$FAILED;
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    return s0;
  }
  function peg$parseIn() {
    var s0, s1, s2, s3;
    if (input.charCodeAt(peg$currPos) === 8712) {
      s0 = peg$c40;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e42);
      }
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.substr(peg$currPos, 2) === peg$c41) {
        s1 = peg$c41;
        peg$currPos += 2;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e43);
        }
      }
      if (s1 !== peg$FAILED) {
        s2 = peg$currPos;
        peg$silentFails++;
        s3 = peg$parseIdentChar();
        peg$silentFails--;
        if (s3 === peg$FAILED) {
          s2 = void 0;
        } else {
          peg$currPos = s2;
          s2 = peg$FAILED;
        }
        if (s2 !== peg$FAILED) {
          s1 = [s1, s2];
          s0 = s1;
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    }
    return s0;
  }
  function peg$parseForall() {
    var s0, s1, s2, s3;
    if (input.charCodeAt(peg$currPos) === 8704) {
      s0 = peg$c42;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e44);
      }
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.substr(peg$currPos, 6) === peg$c43) {
        s1 = peg$c43;
        peg$currPos += 6;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e45);
        }
      }
      if (s1 !== peg$FAILED) {
        s2 = peg$currPos;
        peg$silentFails++;
        s3 = peg$parseIdentChar();
        peg$silentFails--;
        if (s3 === peg$FAILED) {
          s2 = void 0;
        } else {
          peg$currPos = s2;
          s2 = peg$FAILED;
        }
        if (s2 !== peg$FAILED) {
          s1 = [s1, s2];
          s0 = s1;
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    }
    return s0;
  }
  function peg$parseAdditive() {
    var s0, s1, s2, s3, s4, s5, s6, s7;
    s0 = peg$currPos;
    s1 = peg$parseMultiplicative();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      s5 = peg$parseAddOp();
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseMultiplicative();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f29(s1, s5, s7);
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        s5 = peg$parseAddOp();
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseMultiplicative();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f29(s1, s5, s7);
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f30(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseAddOp() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 43) {
      s1 = peg$c44;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e46);
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f31();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      s1 = input.charAt(peg$currPos);
      if (peg$r2.test(s1)) {
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e47);
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f32();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8746) {
          s1 = peg$c45;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e48);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 5) === peg$c46) {
            s2 = peg$c46;
            peg$currPos += 5;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e49);
            }
          }
          if (s2 !== peg$FAILED) {
            s3 = peg$currPos;
            peg$silentFails++;
            s4 = peg$parseIdentChar();
            peg$silentFails--;
            if (s4 === peg$FAILED) {
              s3 = void 0;
            } else {
              peg$currPos = s3;
              s3 = peg$FAILED;
            }
            if (s3 !== peg$FAILED) {
              s2 = [s2, s3];
              s1 = s2;
            } else {
              peg$currPos = s1;
              s1 = peg$FAILED;
            }
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        }
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f33();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          s1 = input.charAt(peg$currPos);
          if (peg$r3.test(s1)) {
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e50);
            }
          }
          if (s1 !== peg$FAILED) {
            peg$savedPos = s0;
            s1 = peg$f34();
          }
          s0 = s1;
        }
      }
    }
    return s0;
  }
  function peg$parseMultiplicative() {
    var s0, s1, s2, s3, s4, s5, s6, s7;
    s0 = peg$currPos;
    s1 = peg$parseUnary();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      s5 = peg$parseMulOp();
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseUnary();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f35(s1, s5, s7);
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        s5 = peg$parseMulOp();
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseUnary();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f35(s1, s5, s7);
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f36(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseMulOp() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r4.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e51);
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f37();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 47) {
        s1 = peg$c47;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e52);
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f38();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8745) {
          s1 = peg$c48;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e53);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 5) === peg$c49) {
            s2 = peg$c49;
            peg$currPos += 5;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e54);
            }
          }
          if (s2 !== peg$FAILED) {
            s3 = peg$currPos;
            peg$silentFails++;
            s4 = peg$parseIdentChar();
            peg$silentFails--;
            if (s4 === peg$FAILED) {
              s3 = void 0;
            } else {
              peg$currPos = s3;
              s3 = peg$FAILED;
            }
            if (s3 !== peg$FAILED) {
              s2 = [s2, s3];
              s1 = s2;
            } else {
              peg$currPos = s1;
              s1 = peg$FAILED;
            }
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        }
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f39();
        }
        s0 = s1;
      }
    }
    return s0;
  }
  function peg$parseUnary() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r5.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e55);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseUnary();
      if (s3 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f40(s3);
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$parsePower();
    }
    return s0;
  }
  function peg$parsePower() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    s1 = peg$parsePostfix();
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 94) {
        s3 = peg$c50;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e56);
        }
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        s5 = peg$parseUnary();
        if (s5 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f41(s1, s5);
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    if (s0 === peg$FAILED) {
      s0 = peg$parsePostfix();
    }
    return s0;
  }
  function peg$parsePostfix() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9;
    s0 = peg$currPos;
    s1 = peg$parsePrimary();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 40) {
        s5 = peg$c9;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e10);
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseTermList();
        if (s7 !== peg$FAILED) {
          s8 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 41) {
            s9 = peg$c11;
            peg$currPos++;
          } else {
            s9 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e12);
            }
          }
          if (s9 !== peg$FAILED) {
            s3 = s7;
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 40) {
          s5 = peg$c9;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e10);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseTermList();
          if (s7 !== peg$FAILED) {
            s8 = peg$parse_();
            if (input.charCodeAt(peg$currPos) === 41) {
              s9 = peg$c11;
              peg$currPos++;
            } else {
              s9 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e12);
              }
            }
            if (s9 !== peg$FAILED) {
              s3 = s7;
            } else {
              peg$currPos = s3;
              s3 = peg$FAILED;
            }
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f42(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parsePrimary() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11;
    s0 = peg$parseNumber();
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 960) {
        s1 = peg$c51;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e57);
        }
      }
      if (s1 === peg$FAILED) {
        s1 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c52) {
          s2 = peg$c52;
          peg$currPos += 2;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e58);
          }
        }
        if (s2 !== peg$FAILED) {
          s3 = peg$currPos;
          peg$silentFails++;
          s4 = peg$parseIdentChar();
          peg$silentFails--;
          if (s4 === peg$FAILED) {
            s3 = void 0;
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
          if (s3 !== peg$FAILED) {
            s2 = [s2, s3];
            s1 = s2;
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f43();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        s1 = peg$parseBuiltinName();
        if (s1 !== peg$FAILED) {
          s2 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 40) {
            s3 = peg$c9;
            peg$currPos++;
          } else {
            s3 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e10);
            }
          }
          if (s3 !== peg$FAILED) {
            s4 = peg$parse_();
            s5 = peg$parseAdditive();
            if (s5 !== peg$FAILED) {
              s6 = peg$parse_();
              if (input.charCodeAt(peg$currPos) === 41) {
                s7 = peg$c11;
                peg$currPos++;
              } else {
                s7 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e12);
                }
              }
              if (s7 !== peg$FAILED) {
                peg$savedPos = s0;
                s0 = peg$f44(s1, s5);
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          s1 = peg$parseRoundingName();
          if (s1 !== peg$FAILED) {
            s2 = peg$parse_();
            if (input.charCodeAt(peg$currPos) === 40) {
              s3 = peg$c9;
              peg$currPos++;
            } else {
              s3 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e10);
              }
            }
            if (s3 !== peg$FAILED) {
              s4 = peg$parse_();
              s5 = peg$parseAdditive();
              if (s5 !== peg$FAILED) {
                s6 = peg$currPos;
                s7 = peg$parse_();
                if (input.charCodeAt(peg$currPos) === 44) {
                  s8 = peg$c13;
                  peg$currPos++;
                } else {
                  s8 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e14);
                  }
                }
                if (s8 !== peg$FAILED) {
                  s9 = peg$parse_();
                  s10 = peg$parseAdditive();
                  if (s10 !== peg$FAILED) {
                    s6 = s10;
                  } else {
                    peg$currPos = s6;
                    s6 = peg$FAILED;
                  }
                } else {
                  peg$currPos = s6;
                  s6 = peg$FAILED;
                }
                if (s6 === peg$FAILED) {
                  s6 = null;
                }
                s7 = peg$parse_();
                if (input.charCodeAt(peg$currPos) === 41) {
                  s8 = peg$c11;
                  peg$currPos++;
                } else {
                  s8 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e12);
                  }
                }
                if (s8 !== peg$FAILED) {
                  peg$savedPos = s0;
                  s0 = peg$f45(s1, s5, s6);
                } else {
                  peg$currPos = s0;
                  s0 = peg$FAILED;
                }
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
          if (s0 === peg$FAILED) {
            s0 = peg$currPos;
            if (input.substr(peg$currPos, 6) === peg$c53) {
              s1 = peg$c53;
              peg$currPos += 6;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e59);
              }
            }
            if (s1 !== peg$FAILED) {
              s2 = peg$parse_();
              if (input.charCodeAt(peg$currPos) === 40) {
                s3 = peg$c9;
                peg$currPos++;
              } else {
                s3 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e10);
                }
              }
              if (s3 !== peg$FAILED) {
                s4 = peg$parse_();
                s5 = peg$parseAdditive();
                if (s5 !== peg$FAILED) {
                  s6 = peg$currPos;
                  s7 = peg$parse_();
                  if (input.charCodeAt(peg$currPos) === 44) {
                    s8 = peg$c13;
                    peg$currPos++;
                  } else {
                    s8 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e14);
                    }
                  }
                  if (s8 !== peg$FAILED) {
                    s9 = peg$parse_();
                    s10 = peg$parseAdditive();
                    if (s10 !== peg$FAILED) {
                      s6 = s10;
                    } else {
                      peg$currPos = s6;
                      s6 = peg$FAILED;
                    }
                  } else {
                    peg$currPos = s6;
                    s6 = peg$FAILED;
                  }
                  if (s6 === peg$FAILED) {
                    s6 = null;
                  }
                  s7 = peg$parse_();
                  if (input.charCodeAt(peg$currPos) === 41) {
                    s8 = peg$c11;
                    peg$currPos++;
                  } else {
                    s8 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e12);
                    }
                  }
                  if (s8 !== peg$FAILED) {
                    peg$savedPos = s0;
                    s0 = peg$f46(s5, s6);
                  } else {
                    peg$currPos = s0;
                    s0 = peg$FAILED;
                  }
                } else {
                  peg$currPos = s0;
                  s0 = peg$FAILED;
                }
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
            if (s0 === peg$FAILED) {
              s0 = peg$currPos;
              if (input.charCodeAt(peg$currPos) === 8730) {
                s1 = peg$c54;
                peg$currPos++;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e60);
                }
              }
              if (s1 !== peg$FAILED) {
                s2 = peg$parse_();
                s3 = peg$parsePrimary();
                if (s3 !== peg$FAILED) {
                  peg$savedPos = s0;
                  s0 = peg$f47(s3);
                } else {
                  peg$currPos = s0;
                  s0 = peg$FAILED;
                }
              } else {
                peg$currPos = s0;
                s0 = peg$FAILED;
              }
              if (s0 === peg$FAILED) {
                s0 = peg$parseInterval();
                if (s0 === peg$FAILED) {
                  s0 = peg$parseSetConst();
                  if (s0 === peg$FAILED) {
                    s0 = peg$currPos;
                    if (input.substr(peg$currPos, 2) === peg$c55) {
                      s1 = peg$c55;
                      peg$currPos += 2;
                    } else {
                      s1 = peg$FAILED;
                      if (peg$silentFails === 0) {
                        peg$fail(peg$e61);
                      }
                    }
                    if (s1 === peg$FAILED) {
                      s1 = peg$currPos;
                      if (input.substr(peg$currPos, 3) === peg$c56) {
                        s2 = peg$c56;
                        peg$currPos += 3;
                      } else {
                        s2 = peg$FAILED;
                        if (peg$silentFails === 0) {
                          peg$fail(peg$e62);
                        }
                      }
                      if (s2 !== peg$FAILED) {
                        s3 = peg$currPos;
                        peg$silentFails++;
                        s4 = peg$parseIdentChar();
                        peg$silentFails--;
                        if (s4 === peg$FAILED) {
                          s3 = void 0;
                        } else {
                          peg$currPos = s3;
                          s3 = peg$FAILED;
                        }
                        if (s3 !== peg$FAILED) {
                          s2 = [s2, s3];
                          s1 = s2;
                        } else {
                          peg$currPos = s1;
                          s1 = peg$FAILED;
                        }
                      } else {
                        peg$currPos = s1;
                        s1 = peg$FAILED;
                      }
                    }
                    if (s1 !== peg$FAILED) {
                      s2 = peg$parse_();
                      if (input.charCodeAt(peg$currPos) === 40) {
                        s3 = peg$c9;
                        peg$currPos++;
                      } else {
                        s3 = peg$FAILED;
                        if (peg$silentFails === 0) {
                          peg$fail(peg$e10);
                        }
                      }
                      if (s3 !== peg$FAILED) {
                        s4 = peg$parse_();
                        s5 = peg$parseAdditive();
                        if (s5 !== peg$FAILED) {
                          s6 = peg$parse_();
                          if (input.charCodeAt(peg$currPos) === 41) {
                            s7 = peg$c11;
                            peg$currPos++;
                          } else {
                            s7 = peg$FAILED;
                            if (peg$silentFails === 0) {
                              peg$fail(peg$e12);
                            }
                          }
                          if (s7 !== peg$FAILED) {
                            peg$savedPos = s0;
                            s0 = peg$f48(s5);
                          } else {
                            peg$currPos = s0;
                            s0 = peg$FAILED;
                          }
                        } else {
                          peg$currPos = s0;
                          s0 = peg$FAILED;
                        }
                      } else {
                        peg$currPos = s0;
                        s0 = peg$FAILED;
                      }
                    } else {
                      peg$currPos = s0;
                      s0 = peg$FAILED;
                    }
                    if (s0 === peg$FAILED) {
                      s0 = peg$currPos;
                      if (input.substr(peg$currPos, 4) === peg$c57) {
                        s1 = peg$c57;
                        peg$currPos += 4;
                      } else {
                        s1 = peg$FAILED;
                        if (peg$silentFails === 0) {
                          peg$fail(peg$e63);
                        }
                      }
                      if (s1 === peg$FAILED) {
                        s1 = peg$currPos;
                        if (input.substr(peg$currPos, 3) === peg$c58) {
                          s2 = peg$c58;
                          peg$currPos += 3;
                        } else {
                          s2 = peg$FAILED;
                          if (peg$silentFails === 0) {
                            peg$fail(peg$e64);
                          }
                        }
                        if (s2 !== peg$FAILED) {
                          s3 = peg$currPos;
                          peg$silentFails++;
                          s4 = peg$parseIdentChar();
                          peg$silentFails--;
                          if (s4 === peg$FAILED) {
                            s3 = void 0;
                          } else {
                            peg$currPos = s3;
                            s3 = peg$FAILED;
                          }
                          if (s3 !== peg$FAILED) {
                            s2 = [s2, s3];
                            s1 = s2;
                          } else {
                            peg$currPos = s1;
                            s1 = peg$FAILED;
                          }
                        } else {
                          peg$currPos = s1;
                          s1 = peg$FAILED;
                        }
                      }
                      if (s1 !== peg$FAILED) {
                        s2 = peg$parse_();
                        if (input.charCodeAt(peg$currPos) === 40) {
                          s3 = peg$c9;
                          peg$currPos++;
                        } else {
                          s3 = peg$FAILED;
                          if (peg$silentFails === 0) {
                            peg$fail(peg$e10);
                          }
                        }
                        if (s3 !== peg$FAILED) {
                          s4 = peg$parse_();
                          s5 = peg$parseAdditive();
                          if (s5 !== peg$FAILED) {
                            s6 = peg$parse_();
                            s7 = peg$parseArrow();
                            if (s7 !== peg$FAILED) {
                              s8 = peg$parse_();
                              s9 = peg$parseAdditive();
                              if (s9 !== peg$FAILED) {
                                s10 = peg$parse_();
                                if (input.charCodeAt(peg$currPos) === 41) {
                                  s11 = peg$c11;
                                  peg$currPos++;
                                } else {
                                  s11 = peg$FAILED;
                                  if (peg$silentFails === 0) {
                                    peg$fail(peg$e12);
                                  }
                                }
                                if (s11 !== peg$FAILED) {
                                  peg$savedPos = s0;
                                  s0 = peg$f49(s5, s9);
                                } else {
                                  peg$currPos = s0;
                                  s0 = peg$FAILED;
                                }
                              } else {
                                peg$currPos = s0;
                                s0 = peg$FAILED;
                              }
                            } else {
                              peg$currPos = s0;
                              s0 = peg$FAILED;
                            }
                          } else {
                            peg$currPos = s0;
                            s0 = peg$FAILED;
                          }
                        } else {
                          peg$currPos = s0;
                          s0 = peg$FAILED;
                        }
                      } else {
                        peg$currPos = s0;
                        s0 = peg$FAILED;
                      }
                      if (s0 === peg$FAILED) {
                        s0 = peg$currPos;
                        if (input.substr(peg$currPos, 2) === peg$c59) {
                          s1 = peg$c59;
                          peg$currPos += 2;
                        } else {
                          s1 = peg$FAILED;
                          if (peg$silentFails === 0) {
                            peg$fail(peg$e65);
                          }
                        }
                        if (s1 === peg$FAILED) {
                          s1 = peg$currPos;
                          if (input.substr(peg$currPos, 3) === peg$c60) {
                            s2 = peg$c60;
                            peg$currPos += 3;
                          } else {
                            s2 = peg$FAILED;
                            if (peg$silentFails === 0) {
                              peg$fail(peg$e66);
                            }
                          }
                          if (s2 !== peg$FAILED) {
                            s3 = peg$currPos;
                            peg$silentFails++;
                            s4 = peg$parseIdentChar();
                            peg$silentFails--;
                            if (s4 === peg$FAILED) {
                              s3 = void 0;
                            } else {
                              peg$currPos = s3;
                              s3 = peg$FAILED;
                            }
                            if (s3 !== peg$FAILED) {
                              s2 = [s2, s3];
                              s1 = s2;
                            } else {
                              peg$currPos = s1;
                              s1 = peg$FAILED;
                            }
                          } else {
                            peg$currPos = s1;
                            s1 = peg$FAILED;
                          }
                        }
                        if (s1 !== peg$FAILED) {
                          s2 = peg$parse_();
                          if (input.charCodeAt(peg$currPos) === 40) {
                            s3 = peg$c9;
                            peg$currPos++;
                          } else {
                            s3 = peg$FAILED;
                            if (peg$silentFails === 0) {
                              peg$fail(peg$e10);
                            }
                          }
                          if (s3 !== peg$FAILED) {
                            s4 = peg$parse_();
                            s5 = peg$parseAdditive();
                            if (s5 !== peg$FAILED) {
                              s6 = peg$parse_();
                              s7 = peg$parseArrow();
                              if (s7 !== peg$FAILED) {
                                s8 = peg$parse_();
                                s9 = peg$parseAdditive();
                                if (s9 !== peg$FAILED) {
                                  s10 = peg$parse_();
                                  if (input.charCodeAt(peg$currPos) === 41) {
                                    s11 = peg$c11;
                                    peg$currPos++;
                                  } else {
                                    s11 = peg$FAILED;
                                    if (peg$silentFails === 0) {
                                      peg$fail(peg$e12);
                                    }
                                  }
                                  if (s11 !== peg$FAILED) {
                                    peg$savedPos = s0;
                                    s0 = peg$f50(s5, s9);
                                  } else {
                                    peg$currPos = s0;
                                    s0 = peg$FAILED;
                                  }
                                } else {
                                  peg$currPos = s0;
                                  s0 = peg$FAILED;
                                }
                              } else {
                                peg$currPos = s0;
                                s0 = peg$FAILED;
                              }
                            } else {
                              peg$currPos = s0;
                              s0 = peg$FAILED;
                            }
                          } else {
                            peg$currPos = s0;
                            s0 = peg$FAILED;
                          }
                        } else {
                          peg$currPos = s0;
                          s0 = peg$FAILED;
                        }
                        if (s0 === peg$FAILED) {
                          s0 = peg$currPos;
                          if (input.charCodeAt(peg$currPos) === 123) {
                            s1 = peg$c61;
                            peg$currPos++;
                          } else {
                            s1 = peg$FAILED;
                            if (peg$silentFails === 0) {
                              peg$fail(peg$e67);
                            }
                          }
                          if (s1 !== peg$FAILED) {
                            s2 = peg$parse_();
                            s3 = peg$parseTermList();
                            if (s3 === peg$FAILED) {
                              s3 = null;
                            }
                            s4 = peg$parse_();
                            if (input.charCodeAt(peg$currPos) === 125) {
                              s5 = peg$c62;
                              peg$currPos++;
                            } else {
                              s5 = peg$FAILED;
                              if (peg$silentFails === 0) {
                                peg$fail(peg$e68);
                              }
                            }
                            if (s5 !== peg$FAILED) {
                              peg$savedPos = s0;
                              s0 = peg$f51(s3);
                            } else {
                              peg$currPos = s0;
                              s0 = peg$FAILED;
                            }
                          } else {
                            peg$currPos = s0;
                            s0 = peg$FAILED;
                          }
                          if (s0 === peg$FAILED) {
                            s0 = peg$currPos;
                            if (input.charCodeAt(peg$currPos) === 40) {
                              s1 = peg$c9;
                              peg$currPos++;
                            } else {
                              s1 = peg$FAILED;
                              if (peg$silentFails === 0) {
                                peg$fail(peg$e10);
                              }
                            }
                            if (s1 !== peg$FAILED) {
                              s2 = peg$parse_();
                              s3 = peg$parseAdditive();
                              if (s3 !== peg$FAILED) {
                                s4 = peg$parse_();
                                if (input.charCodeAt(peg$currPos) === 41) {
                                  s5 = peg$c11;
                                  peg$currPos++;
                                } else {
                                  s5 = peg$FAILED;
                                  if (peg$silentFails === 0) {
                                    peg$fail(peg$e12);
                                  }
                                }
                                if (s5 !== peg$FAILED) {
                                  peg$savedPos = s0;
                                  s0 = peg$f52(s3);
                                } else {
                                  peg$currPos = s0;
                                  s0 = peg$FAILED;
                                }
                              } else {
                                peg$currPos = s0;
                                s0 = peg$FAILED;
                              }
                            } else {
                              peg$currPos = s0;
                              s0 = peg$FAILED;
                            }
                            if (s0 === peg$FAILED) {
                              s0 = peg$currPos;
                              s1 = peg$parseIdent();
                              if (s1 !== peg$FAILED) {
                                peg$savedPos = s0;
                                s1 = peg$f53(s1);
                              }
                              s0 = s1;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    return s0;
  }
  function peg$parseArrow() {
    var s0;
    if (input.charCodeAt(peg$currPos) === 8594) {
      s0 = peg$c63;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e69);
      }
    }
    if (s0 === peg$FAILED) {
      if (input.substr(peg$currPos, 2) === peg$c64) {
        s0 = peg$c64;
        peg$currPos += 2;
      } else {
        s0 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e70);
        }
      }
    }
    return s0;
  }
  function peg$parseBuiltinName() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = peg$currPos;
    if (input.substr(peg$currPos, 4) === peg$c65) {
      s2 = peg$c65;
      peg$currPos += 4;
    } else {
      s2 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e71);
      }
    }
    if (s2 === peg$FAILED) {
      if (input.substr(peg$currPos, 3) === peg$c66) {
        s2 = peg$c66;
        peg$currPos += 3;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e72);
        }
      }
      if (s2 === peg$FAILED) {
        if (input.substr(peg$currPos, 2) === peg$c67) {
          s2 = peg$c67;
          peg$currPos += 2;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e73);
          }
        }
        if (s2 === peg$FAILED) {
          if (input.substr(peg$currPos, 3) === peg$c68) {
            s2 = peg$c68;
            peg$currPos += 3;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e74);
            }
          }
          if (s2 === peg$FAILED) {
            if (input.substr(peg$currPos, 3) === peg$c69) {
              s2 = peg$c69;
              peg$currPos += 3;
            } else {
              s2 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e75);
              }
            }
            if (s2 === peg$FAILED) {
              if (input.substr(peg$currPos, 3) === peg$c70) {
                s2 = peg$c70;
                peg$currPos += 3;
              } else {
                s2 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e76);
                }
              }
              if (s2 === peg$FAILED) {
                if (input.substr(peg$currPos, 3) === peg$c71) {
                  s2 = peg$c71;
                  peg$currPos += 3;
                } else {
                  s2 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e77);
                  }
                }
              }
            }
          }
        }
      }
    }
    if (s2 !== peg$FAILED) {
      s1 = input.substring(s1, peg$currPos);
    } else {
      s1 = s2;
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$currPos;
      peg$silentFails++;
      s3 = peg$parseIdentChar();
      peg$silentFails--;
      if (s3 === peg$FAILED) {
        s2 = void 0;
      } else {
        peg$currPos = s2;
        s2 = peg$FAILED;
      }
      if (s2 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f54(s1);
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseRoundingName() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = peg$currPos;
    if (input.substr(peg$currPos, 5) === peg$c72) {
      s2 = peg$c72;
      peg$currPos += 5;
    } else {
      s2 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e78);
      }
    }
    if (s2 === peg$FAILED) {
      if (input.substr(peg$currPos, 5) === peg$c73) {
        s2 = peg$c73;
        peg$currPos += 5;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e79);
        }
      }
      if (s2 === peg$FAILED) {
        if (input.substr(peg$currPos, 4) === peg$c74) {
          s2 = peg$c74;
          peg$currPos += 4;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e80);
          }
        }
      }
    }
    if (s2 !== peg$FAILED) {
      s1 = input.substring(s1, peg$currPos);
    } else {
      s1 = s2;
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$currPos;
      peg$silentFails++;
      s3 = peg$parseIdentChar();
      peg$silentFails--;
      if (s3 === peg$FAILED) {
        s2 = void 0;
      } else {
        peg$currPos = s2;
        s2 = peg$FAILED;
      }
      if (s2 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f55(s1);
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseInterval() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r6.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e81);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseAdditive();
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 44) {
          s5 = peg$c13;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e14);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseAdditive();
          if (s7 !== peg$FAILED) {
            s8 = peg$parse_();
            s9 = input.charAt(peg$currPos);
            if (peg$r6.test(s9)) {
              peg$currPos++;
            } else {
              s9 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e81);
              }
            }
            if (s9 !== peg$FAILED) {
              peg$savedPos = s0;
              s0 = peg$f56(s1, s3, s7, s9);
            } else {
              peg$currPos = s0;
              s0 = peg$FAILED;
            }
          } else {
            peg$currPos = s0;
            s0 = peg$FAILED;
          }
        } else {
          peg$currPos = s0;
          s0 = peg$FAILED;
        }
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseSetConst() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 8469) {
      s1 = peg$c75;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e82);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 2) === peg$c76) {
        s2 = peg$c76;
        peg$currPos += 2;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e83);
        }
      }
      if (s2 !== peg$FAILED) {
        s3 = peg$currPos;
        peg$silentFails++;
        s4 = peg$parseIdentChar();
        peg$silentFails--;
        if (s4 === peg$FAILED) {
          s3 = void 0;
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
        if (s3 !== peg$FAILED) {
          s2 = [s2, s3];
          s1 = s2;
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      } else {
        peg$currPos = s1;
        s1 = peg$FAILED;
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f57();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 8484) {
        s1 = peg$c77;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e84);
        }
      }
      if (s1 === peg$FAILED) {
        s1 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c78) {
          s2 = peg$c78;
          peg$currPos += 2;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e85);
          }
        }
        if (s2 !== peg$FAILED) {
          s3 = peg$currPos;
          peg$silentFails++;
          s4 = peg$parseIdentChar();
          peg$silentFails--;
          if (s4 === peg$FAILED) {
            s3 = void 0;
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
          if (s3 !== peg$FAILED) {
            s2 = [s2, s3];
            s1 = s2;
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        } else {
          peg$currPos = s1;
          s1 = peg$FAILED;
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f58();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8474) {
          s1 = peg$c79;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e86);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 2) === peg$c80) {
            s2 = peg$c80;
            peg$currPos += 2;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e87);
            }
          }
          if (s2 !== peg$FAILED) {
            s3 = peg$currPos;
            peg$silentFails++;
            s4 = peg$parseIdentChar();
            peg$silentFails--;
            if (s4 === peg$FAILED) {
              s3 = void 0;
            } else {
              peg$currPos = s3;
              s3 = peg$FAILED;
            }
            if (s3 !== peg$FAILED) {
              s2 = [s2, s3];
              s1 = s2;
            } else {
              peg$currPos = s1;
              s1 = peg$FAILED;
            }
          } else {
            peg$currPos = s1;
            s1 = peg$FAILED;
          }
        }
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f59();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 8477) {
            s1 = peg$c81;
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e88);
            }
          }
          if (s1 === peg$FAILED) {
            s1 = peg$currPos;
            if (input.substr(peg$currPos, 2) === peg$c82) {
              s2 = peg$c82;
              peg$currPos += 2;
            } else {
              s2 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e89);
              }
            }
            if (s2 !== peg$FAILED) {
              s3 = peg$currPos;
              peg$silentFails++;
              s4 = peg$parseIdentChar();
              peg$silentFails--;
              if (s4 === peg$FAILED) {
                s3 = void 0;
              } else {
                peg$currPos = s3;
                s3 = peg$FAILED;
              }
              if (s3 !== peg$FAILED) {
                s2 = [s2, s3];
                s1 = s2;
              } else {
                peg$currPos = s1;
                s1 = peg$FAILED;
              }
            } else {
              peg$currPos = s1;
              s1 = peg$FAILED;
            }
          }
          if (s1 !== peg$FAILED) {
            peg$savedPos = s0;
            s1 = peg$f60();
          }
          s0 = s1;
          if (s0 === peg$FAILED) {
            s0 = peg$currPos;
            if (input.charCodeAt(peg$currPos) === 8450) {
              s1 = peg$c83;
              peg$currPos++;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e90);
              }
            }
            if (s1 === peg$FAILED) {
              s1 = peg$currPos;
              if (input.substr(peg$currPos, 2) === peg$c84) {
                s2 = peg$c84;
                peg$currPos += 2;
              } else {
                s2 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e91);
                }
              }
              if (s2 !== peg$FAILED) {
                s3 = peg$currPos;
                peg$silentFails++;
                s4 = peg$parseIdentChar();
                peg$silentFails--;
                if (s4 === peg$FAILED) {
                  s3 = void 0;
                } else {
                  peg$currPos = s3;
                  s3 = peg$FAILED;
                }
                if (s3 !== peg$FAILED) {
                  s2 = [s2, s3];
                  s1 = s2;
                } else {
                  peg$currPos = s1;
                  s1 = peg$FAILED;
                }
              } else {
                peg$currPos = s1;
                s1 = peg$FAILED;
              }
            }
            if (s1 !== peg$FAILED) {
              peg$savedPos = s0;
              s1 = peg$f61();
            }
            s0 = s1;
          }
        }
      }
    }
    return s0;
  }
  function peg$parseNumber() {
    var s0, s1, s2, s3, s4, s5, s6;
    s0 = peg$currPos;
    s1 = peg$currPos;
    s2 = [];
    s3 = input.charAt(peg$currPos);
    if (peg$r7.test(s3)) {
      peg$currPos++;
    } else {
      s3 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e92);
      }
    }
    if (s3 !== peg$FAILED) {
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = input.charAt(peg$currPos);
        if (peg$r7.test(s3)) {
          peg$currPos++;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e92);
          }
        }
      }
    } else {
      s2 = peg$FAILED;
    }
    if (s2 !== peg$FAILED) {
      s1 = input.substring(s1, peg$currPos);
    } else {
      s1 = s2;
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 46) {
        s3 = peg$c85;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e93);
        }
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$currPos;
        s5 = [];
        s6 = input.charAt(peg$currPos);
        if (peg$r7.test(s6)) {
          peg$currPos++;
        } else {
          s6 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e92);
          }
        }
        if (s6 !== peg$FAILED) {
          while (s6 !== peg$FAILED) {
            s5.push(s6);
            s6 = input.charAt(peg$currPos);
            if (peg$r7.test(s6)) {
              peg$currPos++;
            } else {
              s6 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e92);
              }
            }
          }
        } else {
          s5 = peg$FAILED;
        }
        if (s5 !== peg$FAILED) {
          s4 = input.substring(s4, peg$currPos);
        } else {
          s4 = s5;
        }
        if (s4 !== peg$FAILED) {
          s2 = s4;
        } else {
          peg$currPos = s2;
          s2 = peg$FAILED;
        }
      } else {
        peg$currPos = s2;
        s2 = peg$FAILED;
      }
      if (s2 === peg$FAILED) {
        s2 = null;
      }
      peg$savedPos = s0;
      s0 = peg$f62(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseTermList() {
    var s0, s1, s2, s3, s4, s5, s6, s7;
    s0 = peg$currPos;
    s1 = peg$parseAdditive();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 44) {
        s5 = peg$c13;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e14);
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseAdditive();
        if (s7 !== peg$FAILED) {
          s3 = s7;
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 44) {
          s5 = peg$c13;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e14);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseAdditive();
          if (s7 !== peg$FAILED) {
            s3 = s7;
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f63(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseIdentList() {
    var s0, s1, s2, s3, s4, s5, s6, s7;
    s0 = peg$currPos;
    s1 = peg$parseIdent();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      if (input.charCodeAt(peg$currPos) === 44) {
        s5 = peg$c13;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e14);
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseIdent();
        if (s7 !== peg$FAILED) {
          s3 = s7;
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 44) {
          s5 = peg$c13;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e14);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseIdent();
          if (s7 !== peg$FAILED) {
            s3 = s7;
          } else {
            peg$currPos = s3;
            s3 = peg$FAILED;
          }
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      }
      peg$savedPos = s0;
      s0 = peg$f64(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseIdent() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    s1 = peg$currPos;
    s2 = peg$currPos;
    s3 = input.charAt(peg$currPos);
    if (peg$r8.test(s3)) {
      peg$currPos++;
    } else {
      s3 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e94);
      }
    }
    if (s3 !== peg$FAILED) {
      s4 = [];
      s5 = peg$parseIdentChar();
      while (s5 !== peg$FAILED) {
        s4.push(s5);
        s5 = peg$parseIdentChar();
      }
      s3 = [s3, s4];
      s2 = s3;
    } else {
      peg$currPos = s2;
      s2 = peg$FAILED;
    }
    if (s2 !== peg$FAILED) {
      s1 = input.substring(s1, peg$currPos);
    } else {
      s1 = s2;
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = peg$currPos;
      s2 = peg$f65(s1);
      if (s2) {
        s2 = peg$FAILED;
      } else {
        s2 = void 0;
      }
      if (s2 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f66(s1);
      } else {
        peg$currPos = s0;
        s0 = peg$FAILED;
      }
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseIdentChar() {
    var s0;
    s0 = input.charAt(peg$currPos);
    if (peg$r9.test(s0)) {
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e95);
      }
    }
    return s0;
  }
  function peg$parse_() {
    var s0, s1;
    s0 = [];
    s1 = input.charAt(peg$currPos);
    if (peg$r10.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e96);
      }
    }
    while (s1 !== peg$FAILED) {
      s0.push(s1);
      s1 = input.charAt(peg$currPos);
      if (peg$r10.test(s1)) {
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e96);
        }
      }
    }
    return s0;
  }
  function peg$parse__() {
    var s0, s1;
    s0 = [];
    s1 = input.charAt(peg$currPos);
    if (peg$r10.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e96);
      }
    }
    if (s1 !== peg$FAILED) {
      while (s1 !== peg$FAILED) {
        s0.push(s1);
        s1 = input.charAt(peg$currPos);
        if (peg$r10.test(s1)) {
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e96);
          }
        }
      }
    } else {
      s0 = peg$FAILED;
    }
    return s0;
  }
  peg$result = peg$startRuleFunction();
  if (options.peg$library) {
    return (
      /** @type {any} */
      {
        peg$result,
        peg$currPos,
        peg$FAILED,
        peg$maxFailExpected,
        peg$maxFailPos
      }
    );
  }
  if (peg$result !== peg$FAILED && peg$currPos === input.length) {
    return peg$result;
  } else {
    if (peg$result !== peg$FAILED && peg$currPos < input.length) {
      peg$fail(peg$endExpectation());
    }
    throw peg$buildStructuredError(
      peg$maxFailExpected,
      peg$maxFailPos < input.length ? input.charAt(peg$maxFailPos) : null,
      peg$maxFailPos < input.length ? peg$computeLocation(peg$maxFailPos, peg$maxFailPos + 1) : peg$computeLocation(peg$maxFailPos, peg$maxFailPos)
    );
  }
}

// src/syntax/parse.ts
var S4MSyntaxError = class extends Error {
};
function foldAll(st) {
  const f = (t) => t ? fold(t) : t;
  switch (st.kind) {
    case "let-def":
      return { ...st, value: fold(st.value) };
    case "let-in":
      return { ...st, set: fold(st.set), cond: f(st.cond) };
    case "assume":
    case "why":
    case "query":
      return { ...st, prop: fold(st.prop) };
    case "theorem":
      return { ...st, body: fold(st.body) };
    case "factor":
    case "eval":
      return { ...st, expr: fold(st.expr) };
    default:
      return st;
  }
}
function parseStatement(line) {
  try {
    return foldAll(peg$parse(line));
  } catch (e) {
    if (e instanceof peg$SyntaxError) {
      const col = e.location.start.column;
      throw new S4MSyntaxError(`Unrecognized syntax (column ${col}): "${line.slice(col - 1, col + 20)}"`);
    }
    throw e;
  }
}

// src/core/kb.ts
function formatRefs(style, ns) {
  if (ns.length === 1) return `${style} ${ns[0]}`;
  return `${style}s ${ns.slice(0, -1).join(", ")} and ${ns[ns.length - 1]}`;
}
var KB = class _KB {
  constructor() {
    this.facts = /* @__PURE__ */ new Map();
    this.symbols = /* @__PURE__ */ new Map();
    this.theorems = [];
    /** User hypotheses (memberships, "such that", Assume), used to look for examples. */
    this.hyps = [];
    this.refStyle = "statement";
  }
  clone() {
    const k = new _KB();
    k.facts = new Map(this.facts);
    k.symbols = new Map(this.symbols);
    k.theorems = [...this.theorems];
    k.hyps = [...this.hyps];
    k.refStyle = this.refStyle;
    return k;
  }
  restore(from) {
    this.facts = from.facts;
    this.symbols = from.symbols;
    this.theorems = from.theorems;
    this.hyps = from.hyps;
  }
};

// src/core/intervals.ts
var SCALE = 10n ** 40n;
var PI_DIGITS = 314159265358979323846264338327950288419716939937510n;
var PI_DEN = 10n ** 50n;
var PI = { lo: { p: PI_DIGITS - 1n, q: PI_DEN }, hi: { p: PI_DIGITS + 1n, q: PI_DEN } };
var cmp = (a, b) => {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
};
var add = (a, b) => ({ p: a.p * b.q + b.p * a.q, q: a.q * b.q });
var mul = (a, b) => ({ p: a.p * b.p, q: a.q * b.q });
var neg = (a) => ({ p: -a.p, q: a.q });
var min = (...xs) => xs.reduce((m, x) => cmp(x, m) < 0 ? x : m);
var max = (...xs) => xs.reduce((m, x) => cmp(x, m) > 0 ? x : m);
function floorDiv(a, b) {
  const q2 = a / b;
  return a % b !== 0n && a < 0n !== b < 0n ? q2 - 1n : q2;
}
function down(a) {
  return { p: floorDiv(a.p * SCALE, a.q), q: SCALE };
}
function up(a) {
  return { p: -floorDiv(-a.p * SCALE, a.q), q: SCALE };
}
var tidy = (i) => ({ lo: down(i.lo), hi: up(i.hi) });
function isqrt(n) {
  if (n < 2n) return n;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  while (x * x > n) x = (x + n / x) / 2n;
  while ((x + 1n) * (x + 1n) <= n) x++;
  return x;
}
function sqrtDown(a) {
  return { p: isqrt(floorDiv(a.p * SCALE * SCALE, a.q)), q: SCALE };
}
function sqrtUp(a) {
  const r = sqrtDown(a);
  return mul(r, r).p * a.q === a.p * r.q * r.q ? r : { p: r.p + 1n, q: SCALE };
}
function iMul(a, b) {
  const ps = [mul(a.lo, b.lo), mul(a.lo, b.hi), mul(a.hi, b.lo), mul(a.hi, b.hi)];
  return { lo: min(...ps), hi: max(...ps) };
}
function iInv(a) {
  if (cmp(a.lo, { p: 0n, q: 1n }) <= 0 && cmp(a.hi, { p: 0n, q: 1n }) >= 0) return null;
  return { lo: { p: a.hi.q, q: a.hi.p }, hi: { p: a.lo.q, q: a.lo.p } };
}
function normalize(a) {
  return a.q < 0n ? { p: -a.p, q: -a.q } : a;
}
function enclose(t) {
  if (t.t === "num") return { lo: { p: t.p, q: t.q }, hi: { p: t.p, q: t.q } };
  if (t.t !== "op") return null;
  if (t.op === "pi") return PI;
  const args = t.args.map(enclose);
  if (args.some((a2) => a2 === null)) return null;
  const [a, b] = args;
  let r;
  switch (t.op) {
    case "add":
      r = { lo: add(a.lo, b.lo), hi: add(a.hi, b.hi) };
      break;
    case "sub":
      r = { lo: add(a.lo, neg(b.hi)), hi: add(a.hi, neg(b.lo)) };
      break;
    case "neg":
      r = { lo: neg(a.hi), hi: neg(a.lo) };
      break;
    case "mul":
      r = iMul(a, b);
      break;
    case "div": {
      const inv2 = iInv(b);
      r = inv2 && iMul(a, { lo: normalize(inv2.lo), hi: normalize(inv2.hi) });
      break;
    }
    case "pow": {
      const e = t.args[1];
      if (e.t !== "num" || e.q !== 1n || e.p > 64n || e.p < -64n) return null;
      let acc = { lo: { p: 1n, q: 1n }, hi: { p: 1n, q: 1n } };
      for (let i = 0n; i < (e.p < 0n ? -e.p : e.p); i++) acc = tidy(iMul(acc, a));
      if (e.p < 0n) {
        const inv2 = iInv(acc);
        r = inv2 && { lo: normalize(inv2.lo), hi: normalize(inv2.hi) };
      } else r = acc;
      break;
    }
    case "fn:sqrt":
      if (cmp(a.lo, { p: 0n, q: 1n }) < 0) return null;
      r = { lo: sqrtDown(a.lo), hi: sqrtUp(a.hi) };
      break;
    case "fn:abs": {
      const zero = { p: 0n, q: 1n };
      if (cmp(a.lo, zero) >= 0) r = a;
      else if (cmp(a.hi, zero) <= 0) r = { lo: neg(a.hi), hi: neg(a.lo) };
      else r = { lo: zero, hi: max(neg(a.lo), a.hi) };
      break;
    }
    default:
      return null;
  }
  return r && tidy(r);
}
function compareByBounds(a, b) {
  const ia = enclose(a);
  const ib = enclose(b);
  if (!ia || !ib) return null;
  if (cmp(ia.hi, ib.lo) < 0) return -1;
  if (cmp(ia.lo, ib.hi) > 0) return 1;
  if (cmp(ia.lo, ia.hi) === 0 && cmp(ib.lo, ib.hi) === 0 && cmp(ia.lo, ib.lo) === 0) return 0;
  return null;
}

// src/core/deciders.ts
var BOUNDS = "numerical bounds (interval arithmetic)";
var isNum = (t) => t.t === "num";
function cmp2(a, b) {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
}
var ORDER = ["N", "Z", "Q", "R", "C"];
function numIn(n, s) {
  switch (s) {
    case "N":
      return n.q === 1n && n.p >= 0n;
    case "Z":
      return n.q === 1n;
    default:
      return true;
  }
}
var INTERVAL_OPS = ["icc", "ioo", "ico", "ioc"];
function decide(p) {
  if (p.t !== "op") return null;
  const [a, b] = p.args;
  switch (p.op) {
    case "not": {
      const d = decide(a);
      return d && { value: !d.value, by: d.by };
    }
    case "lt": {
      if (isNum(a) && isNum(b)) return { value: cmp2(a, b) < 0, by: "exact computation" };
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c < 0, by: BOUNDS };
    }
    case "le": {
      if (isNum(a) && isNum(b)) return { value: cmp2(a, b) <= 0, by: "exact computation" };
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c <= 0, by: BOUNDS };
    }
    case "eq": {
      if (isNum(a) && isNum(b)) return { value: cmp2(a, b) === 0, by: "exact computation" };
      if (key(a) === key(b)) return { value: true, by: "identity" };
      const c = compareByBounds(a, b);
      return c === -1 || c === 1 ? { value: false, by: BOUNDS } : null;
    }
    case "in":
      if (b.t === "op" && (b.op === "setminus" || b.op === "union" || b.op === "inter")) {
        const l = decide({ t: "op", op: "in", args: [a, b.args[0]] });
        const r = decide({ t: "op", op: "in", args: [a, b.args[1]] });
        const by = l?.by ?? r?.by ?? "exact computation";
        if (b.op === "setminus") {
          if (l && !l.value) return { value: false, by };
          if (r && r.value) return { value: false, by };
          return l && r ? { value: true, by } : null;
        }
        if (b.op === "union") {
          if (l && l.value || r && r.value) return { value: true, by };
          return l && r ? { value: false, by } : null;
        }
        if (l && !l.value || r && !r.value) return { value: false, by };
        return l && r ? { value: true, by } : null;
      }
      if (isNum(a) && b.t === "set") return { value: numIn(a, b.name), by: `definition of ${"\u2115\u2124\u211A\u211D\u2102"[ORDER.indexOf(b.name)]}` };
      if (isNum(a) && b.t === "op" && INTERVAL_OPS.includes(b.op) && isNum(b.args[0]) && isNum(b.args[1])) {
        const lo = cmp2(a, b.args[0]);
        const hi = cmp2(a, b.args[1]);
        const okLo = b.op === "icc" || b.op === "ico" ? lo >= 0 : lo > 0;
        const okHi = b.op === "icc" || b.op === "ioc" ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: "exact computation" };
      }
      if (b.t === "op" && b.op === "finite" && b.args.every(isNum) && isNum(a)) {
        return { value: b.args.some((e) => cmp2(a, e) === 0), by: "exact computation" };
      }
      if (!isNum(a) && b.t === "set" && (b.name === "R" || b.name === "C") && enclose(a)) {
        return { value: true, by: BOUNDS };
      }
      if (!isNum(a) && b.t === "op" && INTERVAL_OPS.includes(b.op)) {
        const lo = compareByBounds(a, b.args[0]);
        const hi = compareByBounds(a, b.args[1]);
        if (lo === null || hi === null) return null;
        const okLo = b.op === "icc" || b.op === "ico" ? lo >= 0 : lo > 0;
        const okHi = b.op === "icc" || b.op === "ioc" ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: BOUNDS };
      }
      return null;
    case "subset":
      if (a.t === "set" && b.t === "set") {
        return { value: ORDER.indexOf(a.name) <= ORDER.indexOf(b.name), by: "\u2115 \u2282 \u2124 \u2282 \u211A \u2282 \u211D \u2282 \u2102" };
      }
      if (a.t === "op" && INTERVAL_OPS.includes(a.op) && b.t === "set" && (b.name === "R" || b.name === "C")) {
        return { value: true, by: "definition of an interval" };
      }
      return null;
  }
  return null;
}

// src/core/linear.ts
function gcd2(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}
function q(p, d = 1n) {
  if (d < 0n) [p, d] = [-p, -d];
  const g = gcd2(p, d) || 1n;
  return { p: p / g, q: d / g };
}
var ZERO = q(0n);
var ONE = q(1n);
var add2 = (a, b) => q(a.p * b.q + b.p * a.q, a.q * b.q);
var mul2 = (a, b) => q(a.p * b.p, a.q * b.q);
var neg2 = (a) => q(-a.p, a.q);
var inv = (a) => q(a.q, a.p);
var abs = (a) => a.p < 0n ? neg2(a) : a;
var qKey = (a) => `${a.p}/${a.q}`;
var constant = (k) => ({ c: /* @__PURE__ */ new Map(), k });
function combine(u, a, v, b) {
  const c = /* @__PURE__ */ new Map();
  for (const [x, cx] of u.c) c.set(x, mul2(a, cx));
  for (const [x, cx] of v.c) {
    const s = add2(c.get(x) ?? ZERO, mul2(b, cx));
    if (s.p === 0n) c.delete(x);
    else c.set(x, s);
  }
  return { c, k: add2(mul2(a, u.k), mul2(b, v.k)) };
}
var scale = (u, a) => combine(u, a, constant(ZERO), ZERO);
var NOT_ARITHMETIC = /* @__PURE__ */ new Set([
  "finite",
  "icc",
  "ioo",
  "ico",
  "ioc",
  "Pow",
  "FA",
  "Fun",
  "setminus",
  "union",
  "inter",
  "tuple",
  "and",
  "or",
  "not",
  "implies",
  "in",
  "eq",
  "lt",
  "le",
  "gt",
  "ge",
  "subset"
]);
function hasObject(t) {
  if (t.t === "sym") return true;
  return t.t === "op" && t.args.some(hasObject);
}
function hasVar(t) {
  if (t.t === "var") return true;
  return t.t === "op" && t.args.some(hasVar);
}
var atomTerms = /* @__PURE__ */ new Map();
function atom(t) {
  if (t.t === "set" || t.t === "var" || hasVar(t)) return null;
  if (t.t === "op" && NOT_ARITHMETIC.has(t.op)) return null;
  const k = key(t);
  atomTerms.set(k, t);
  return { c: /* @__PURE__ */ new Map([[k, ONE]]), k: ZERO };
}
function linearize(t) {
  switch (t.t) {
    case "num":
      return constant(q(t.p, t.q));
    case "sym":
      return atom(t);
    case "op": {
      const [l, r] = t.args.length <= 2 ? t.args.map(linearize) : [null, null];
      switch (t.op) {
        case "add":
          return l && r ? combine(l, ONE, r, ONE) : null;
        case "sub":
          return l && r ? combine(l, ONE, r, neg2(ONE)) : null;
        case "neg":
          return l ? scale(l, neg2(ONE)) : null;
        case "mul":
          if (l && r && !l.c.size) return scale(r, l.k);
          if (l && r && !r.c.size) return scale(l, r.k);
          return atom(t);
        // x·y: an object of its own
        case "div":
          if (l && r && !r.c.size && r.k.p !== 0n) return scale(l, inv(r.k));
          return atom(t);
      }
      return atom(t);
    }
  }
  return null;
}
function constraintOf(p) {
  if (p.t !== "op") return null;
  const diff = (a2, b2) => {
    const u = linearize(a2);
    const v = linearize(b2);
    return u && v ? combine(u, ONE, v, neg2(ONE)) : null;
  };
  const make = (a2, b2, rel) => {
    const f = diff(a2, b2);
    return f ? { f, rel } : null;
  };
  const [a, b] = p.args;
  switch (p.op) {
    case "lt":
      return make(a, b, "lt");
    case "le":
      return make(a, b, "le");
    case "gt":
      return make(b, a, "lt");
    case "ge":
      return make(b, a, "le");
    case "eq":
      return make(a, b, "eq");
    case "not": {
      const i = p.args[0];
      if (i.t !== "op") return null;
      const [u, v] = i.args;
      switch (i.op) {
        case "eq":
          return make(u, v, "ne");
        case "lt":
          return make(v, u, "le");
        // ¬(u < v): v ≤ u
        case "le":
          return make(v, u, "lt");
        case "gt":
          return make(u, v, "le");
        case "ge":
          return make(u, v, "lt");
      }
    }
  }
  return null;
}
function negation(f, rel) {
  switch (rel) {
    case "lt":
      return { f: scale(f, neg2(ONE)), rel: "le" };
    // f ≥ 0
    case "le":
      return { f: scale(f, neg2(ONE)), rel: "lt" };
    // f > 0
    case "eq":
      return { f, rel: "ne" };
    case "ne":
      return { f, rel: "eq" };
  }
}
function falseConstant(c) {
  if (c.f.c.size) return false;
  const s = c.f.k.p;
  return { lt: s >= 0n, le: s > 0n, eq: s !== 0n, ne: s === 0n }[c.rel];
}
function union(...sets) {
  const u = /* @__PURE__ */ new Set();
  for (const s of sets) for (const f of s) u.add(f);
  return u;
}
var cert = (c) => ({ from: c.from, rounded: !!c.rounded });
var merge = (...cs) => ({ from: union(...cs.map((c) => c.from)), rounded: cs.some((c) => c.rounded) });
var INTEGER_SETS = ["N", "Z"];
function integerProof(kb, t) {
  if (t.t === "num") return t.q === 1n ? /* @__PURE__ */ new Set() : null;
  if (t.t === "sym") {
    for (const name of INTEGER_SETS) {
      const f = kb.facts.get(key({ t: "op", op: "in", args: [t, { t: "set", name }] }));
      if (f) return /* @__PURE__ */ new Set([f]);
    }
    return null;
  }
  if (t.t !== "op") return null;
  if (t.op === "pow") {
    const [b, e] = t.args;
    const pb = integerProof(kb, b);
    return pb && e.t === "num" && e.q === 1n && e.p >= 0n ? pb : null;
  }
  if (t.op === "add" || t.op === "sub" || t.op === "mul" || t.op === "neg") {
    const ps = t.args.map((a) => integerProof(kb, a));
    return ps.every((x) => x) ? union(...ps) : null;
  }
  return null;
}
function lcm(a, b) {
  return a / gcd2(a, b) * b;
}
var floorQ = (a) => a.p >= 0n ? a.p / a.q : -((-a.p + a.q - 1n) / a.q);
var ceilQ = (a) => -floorQ(neg2(a));
function round(c, ints) {
  if (!c.f.c.size || ![...c.f.c.keys()].every((x) => ints.has(x))) return c;
  let den = 1n;
  for (const v of c.f.c.values()) den = lcm(den, v.q);
  let g = 0n;
  for (const v of c.f.c.values()) g = gcd2(g, v.p * (den / v.q));
  const f = scale(c.f, q(den, g));
  const k = f.k;
  const why = union(c.from, ...[...c.f.c.keys()].map((x) => ints.get(x)));
  const withConstant = (n) => ({ c: f.c, k: q(n) });
  switch (c.rel) {
    case "eq":
      if (k.q !== 1n) return { f: constant(ONE), rel: "eq", from: why, rounded: true };
      return { ...c, f };
    case "lt":
      return { f: withConstant(floorQ(k) + 1n), rel: "le", from: why, rounded: true };
    case "le":
      if (k.q === 1n) return { ...c, f };
      return { f: withConstant(ceilQ(k)), rel: "le", from: why, rounded: true };
    case "ne":
      return k.q !== 1n ? null : { ...c, f };
  }
}
function roundAll(cs, ints) {
  return cs.map((c) => round(c, ints)).filter((c) => c !== null);
}
var LIMIT = 3e3;
function contradiction(input, ints) {
  let cs = roundAll(input, ints);
  for (const c of cs) if (falseConstant(c)) return cert(c);
  for (; ; ) {
    const i = cs.findIndex((c) => c.rel === "eq" && c.f.c.size > 0);
    if (i < 0) break;
    const e = cs[i];
    const [x, cx] = e.f.c.entries().next().value;
    cs = roundAll(cs.filter((_, j) => j !== i).map((c) => {
      const cy = c.f.c.get(x);
      if (!cy) return c;
      return {
        f: combine(c.f, ONE, e.f, neg2(mul2(cy, inv(cx)))),
        rel: c.rel,
        from: union(c.from, e.from),
        rounded: c.rounded || e.rounded
      };
    }), ints);
    for (const c of cs) if (falseConstant(c)) return cert(c);
  }
  let ineqs = cs.filter((c) => c.f.c.size > 0);
  while (ineqs.length) {
    const count = /* @__PURE__ */ new Map();
    for (const c of ineqs) {
      for (const [x, cx] of c.f.c) {
        const n = count.get(x) ?? [0, 0];
        n[cx.p > 0n ? 0 : 1]++;
        count.set(x, n);
      }
    }
    let best = "";
    let cost = Infinity;
    for (const [x, [pos2, negs2]] of count) {
      const k = pos2 * negs2 - pos2 - negs2;
      if (k < cost) [best, cost] = [x, k];
    }
    const pos = [];
    const negs = [];
    const rest = [];
    for (const c of ineqs) {
      const cx = c.f.c.get(best);
      if (!cx) rest.push(c);
      else (cx.p > 0n ? pos : negs).push(c);
    }
    const next = /* @__PURE__ */ new Map();
    const keep = (raw) => {
      const c = round(raw, ints);
      if (!c.f.c.size) return falseConstant(c) ? cert(c) : null;
      const [, first] = c.f.c.entries().next().value;
      const n = scale(c.f, inv(abs(first)));
      const k = [...n.c].map(([x, v]) => `${x}:${qKey(v)}`).join(",") + `|${qKey(n.k)}`;
      const old = next.get(k);
      if (!old || c.rel === "lt" && old.rel === "le") next.set(k, c);
      return null;
    };
    for (const c of rest) keep(c);
    for (const a of pos) {
      for (const b of negs) {
        const ca = a.f.c.get(best);
        const cb = b.f.c.get(best);
        const f = combine(a.f, neg2(cb), b.f, ca);
        const rel = a.rel === "lt" || b.rel === "lt" ? "lt" : "le";
        const found = keep({ f, rel, from: union(a.from, b.from), rounded: a.rounded || b.rounded });
        if (found) return found;
      }
    }
    if (next.size > LIMIT) return null;
    ineqs = [...next.values()];
  }
  return null;
}
var SPLITS = 16;
function contradictionWithNe(input, ints, budget = { splits: SPLITS }) {
  const cs = roundAll(input, ints);
  const plain = cs.filter((c) => c.rel !== "ne");
  const base = contradiction(plain, ints);
  if (base) return base;
  const nes = cs.filter((c) => c.rel === "ne");
  for (const d of nes) {
    const below = contradiction([...plain, { ...d, rel: "lt" }], ints);
    if (!below) continue;
    const above = contradiction([...plain, { ...d, f: scale(d.f, neg2(ONE)), rel: "lt" }], ints);
    if (above) return merge(below, above, cert(d));
  }
  for (const d of nes) {
    if (!d.f.c.size || ![...d.f.c.keys()].every((x) => ints.has(x)) || budget.splits <= 0) continue;
    budget.splits--;
    const others = cs.filter((c) => c !== d);
    const why = union(d.from, ...[...d.f.c.keys()].map((x) => ints.get(x)));
    const low = contradictionWithNe([...others, { f: combine(d.f, ONE, constant(ONE), ONE), rel: "le", from: why }], ints, budget);
    if (!low) continue;
    const high = contradictionWithNe([...others, { f: combine(d.f, neg2(ONE), constant(ONE), ONE), rel: "le", from: why }], ints, budget);
    if (high) return merge(low, high, { from: why, rounded: true });
  }
  return null;
}
var BY = "linear arithmetic";
var BY_INTEGERS = "linear arithmetic on integers";
var factConstraint = /* @__PURE__ */ new WeakMap();
function constraintOfFact(f) {
  if (!factConstraint.has(f)) factConstraint.set(f, constraintOf(f.prop));
  return factConstraint.get(f);
}
function relevant(kb, goal, except) {
  const all = [];
  for (const fact of kb.facts.values()) {
    if (fact === except) continue;
    const c = constraintOfFact(fact);
    if (c && c.f.c.size) all.push({ ...c, from: /* @__PURE__ */ new Set([fact]) });
  }
  const objects = new Set(goal.c.keys());
  const chosen = /* @__PURE__ */ new Set();
  for (let grew = true; grew; ) {
    grew = false;
    for (const c of all) {
      if (chosen.has(c) || ![...c.f.c.keys()].some((x) => objects.has(x))) continue;
      chosen.add(c);
      for (const x of c.f.c.keys()) objects.add(x);
      grew = true;
    }
  }
  return all.filter((c) => chosen.has(c));
}
function integers(kb, cs, except) {
  const ints = /* @__PURE__ */ new Map();
  for (const c of cs) {
    for (const x of c.f.c.keys()) {
      if (ints.has(x)) continue;
      const t = atomTerms.get(x);
      const proof = t && integerProof(kb, t);
      if (proof && !(except && proof.has(except))) ints.set(x, proof);
    }
  }
  return ints;
}
function implies(facts, f, rel, ints) {
  const none = /* @__PURE__ */ new Set();
  if (rel === "eq") {
    const a = contradictionWithNe([...facts, { f, rel: "lt", from: none }], ints);
    const b = a && contradictionWithNe([...facts, { f: scale(f, neg2(ONE)), rel: "lt", from: none }], ints);
    return a && b ? merge(a, b) : null;
  }
  const n = negation(f, rel);
  return contradictionWithNe([...facts, { ...n, from: none }], ints);
}
var cache = /* @__PURE__ */ new WeakMap();
function decideLinear(kb, p, except) {
  const goal = constraintOf(p);
  if (!goal) return null;
  if (!goal.f.c.size) {
    const holds = !falseConstant(goal);
    return hasObject(p) ? { value: holds, by: BY, facts: [] } : null;
  }
  let perState = cache.get(kb.facts);
  if (!perState) cache.set(kb.facts, perState = /* @__PURE__ */ new Map());
  const id = `${kb.facts.size}|${key(p)}|${except ? key(except.prop) : ""}`;
  if (perState.has(id)) return perState.get(id);
  const facts = relevant(kb, goal.f, except);
  const ints = integers(kb, [goal, ...facts], except);
  let result = null;
  if (facts.length || ints.size) {
    const order = [...kb.facts.values()];
    const sorted = (s) => [...s].sort((a, b) => order.indexOf(a) - order.indexOf(b));
    const decided = (value, c) => ({ value, by: c.rounded ? BY_INTEGERS : BY, facts: sorted(c.from) });
    const yes = implies(facts, goal.f, goal.rel, ints);
    if (yes) result = decided(true, yes);
    else {
      const n = negation(goal.f, goal.rel);
      const no = implies(facts, n.f, n.rel, ints);
      if (no) result = decided(false, no);
    }
  }
  perState.set(id, result);
  return result;
}
function linearProof(prop, d) {
  if (d.value && d.facts.length === 1 && key(d.facts[0].prop) === key(prop)) return d.facts[0].proof;
  return { prop, kind: "decider", label: d.by, children: d.facts.map((f) => f.proof) };
}

// src/core/witness.ts
var REALS = [0n, 1n, -1n, 2n, -2n, 3n, -3n, 10n, -10n].map((n) => num(n)).concat([num(1n, 2n), num(-1n, 2n), num(1n, 3n)]);
var CANDIDATES = {
  N: [0n, 1n, 2n, 3n, 10n].map((n) => num(n)),
  Z: [0n, 1n, -1n, 2n, -2n, 3n, -3n, 10n, -10n].map((n) => num(n)),
  Q: REALS,
  R: REALS,
  C: REALS
};
var MAX_COMBINATIONS = 2e3;
function candidatesFor(set) {
  if (set.t === "set") return CANDIDATES[set.name];
  if (set.t === "op" && (set.op === "setminus" || set.op === "inter")) return candidatesFor(set.args[0]);
  if (set.t === "op" && set.op === "union") {
    const l = candidatesFor(set.args[0]);
    const r = candidatesFor(set.args[1]);
    return l && r ? [...l, ...r] : null;
  }
  if (set.t === "op" && set.op === "finite" && set.args.every((a) => a.t === "num")) return set.args;
  if (set.t === "op" && ["icc", "ioo", "ico", "ioc"].includes(set.op)) {
    const [a, b] = set.args;
    if (a.t !== "num" || b.t !== "num") return null;
    const at = (k, n) => num(a.p * b.q * (n - k) + b.p * a.q * k, a.q * b.q * n);
    return [a, b, at(1n, 2n), at(1n, 4n), at(3n, 4n), at(1n, 3n)];
  }
  return null;
}
function findWitnesses(kb, prop) {
  const isGeneric = (n) => kb.symbols.get(n)?.kind === "generic";
  const involved = new Set([...symbolsOf(prop)].filter(isGeneric));
  if (involved.size === 0) return null;
  let relevant2 = [];
  for (let changed = true; changed; ) {
    changed = false;
    relevant2 = kb.hyps.map((h) => canonical(h.prop)).filter((h) => [...symbolsOf(h)].some((s) => involved.has(s)));
    for (const h of relevant2) {
      for (const s of symbolsOf(h)) {
        if (isGeneric(s) && !involved.has(s)) {
          involved.add(s);
          changed = true;
        }
      }
    }
  }
  const names = [...involved];
  const pools = [];
  for (const n of names) {
    const decl = relevant2.find((h) => h.t === "op" && h.op === "in" && h.args[0].t === "sym" && h.args[0].name === n);
    const pool = decl && decl.t === "op" ? candidatesFor(decl.args[1]) : null;
    if (!pool) return null;
    pools.push(pool);
  }
  let whenTrue = null;
  let whenFalse = null;
  const indices = names.map(() => 0);
  for (let count = 0; count < MAX_COMBINATIONS; count++) {
    const values = new Map(names.map((n, i2) => [n, pools[i2][indices[i2]]]));
    const satisfied = relevant2.every((h) => decide(replaceSymbols(h, values))?.value === true);
    if (satisfied) {
      const d = decide(replaceSymbols(canonical(prop), values));
      if (d?.value === true && !whenTrue) whenTrue = values;
      if (d?.value === false && !whenFalse) whenFalse = values;
      if (whenTrue && whenFalse) return { whenTrue, whenFalse };
    }
    let i = 0;
    while (i < names.length && ++indices[i] === pools[i].length) indices[i++] = 0;
    if (i === names.length) break;
  }
  return null;
}

// src/core/prover.ts
var FORWARD_LIMIT = 5e3;
var BACKWARD_DEPTH = 8;
var BACKWARD_BUDGET = 2e4;
var Contradiction = class extends Error {
  constructor(fact, reason, other) {
    super(`Contradiction: ${show(fact.prop)} \u2014 ${reason}`);
    this.fact = fact;
    this.reason = reason;
    this.other = other;
  }
};
function* matchPremises(kb, premises, s) {
  if (premises.length === 0) {
    yield [s, []];
    return;
  }
  const g = substitute(premises[0], s);
  const rest = premises.slice(1);
  if (isGround(g)) {
    const d = decide(g);
    if (d) {
      if (d.value) for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [deciderProof(g, d.by), ...ps]];
      return;
    }
    const lin = decideLinear(kb, g);
    if (lin) {
      if (lin.value) for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [linearProof(g, lin), ...ps]];
      return;
    }
    const f = kb.facts.get(key(g));
    if (f) for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [f.proof, ...ps]];
    return;
  }
  for (const f of kb.facts.values()) {
    const u = unify(g, f.prop, s);
    if (u) for (const [s2, ps] of matchPremises(kb, rest, u)) yield [s2, [f.proof, ...ps]];
  }
}
function deciderProof(prop, by) {
  return { prop, kind: "decider", label: by, children: [] };
}
function sources(proof, acc = /* @__PURE__ */ new Set()) {
  if (proof.kind === "hyp" && proof.at !== void 0) acc.add(proof.at);
  for (const c of proof.children) sources(c, acc);
  return [...acc].sort((a, b) => a - b);
}
function located(kb, fact) {
  const ns = sources(fact.proof);
  if (!ns.length) return show(fact.prop);
  return `${show(fact.prop)} ${fact.proof.kind === "hyp" ? "in" : "from"} ${formatRefs(kb.refStyle, ns)}`;
}
function checkConsistency(kb, f) {
  const p = f.prop;
  const d = decide(p);
  if (d && !d.value) throw new Contradiction(f, `it is false (${d.by})`, null);
  const lin = decideLinear(kb, p, f);
  if (lin && !lin.value && !lin.facts.length) throw new Contradiction(f, `it is false (${lin.by})`, null);
  if (lin && !lin.value) {
    throw new Contradiction(f, `by ${lin.by}, it contradicts ${lin.facts.map((x) => located(kb, x)).join(", ")}`, lin.facts[0]?.proof ?? null);
  }
  if (p.t === "op" && p.op === "not") {
    const inner = p.args[0];
    const known = kb.facts.get(key(inner));
    if (known) throw new Contradiction(f, `whereas ${located(kb, known)} is established`, known.proof);
    const di = decide(inner);
    if (di && di.value) throw new Contradiction(f, `whereas ${show(inner)} is true (${di.by})`, null);
  } else {
    const neg3 = kb.facts.get(key(op("not", p)));
    if (neg3) throw new Contradiction(f, `whereas its negation ${located(kb, neg3)} is established`, neg3.proof);
  }
}
function assertFact(kb, prop, proof) {
  const queue = [{ prop: canonical(prop), proof }];
  let steps = 0;
  while (queue.length > 0) {
    const f = queue.shift();
    const p = f.prop;
    if (p.t === "op" && p.op === "and") {
      for (const part of p.args) {
        const proof2 = f.proof.kind === "hyp" ? { ...f.proof, prop: part } : { prop: part, kind: "decider", label: "part of a conjunction", children: [f.proof] };
        queue.push({ prop: part, proof: proof2 });
      }
      continue;
    }
    const inner = p.t === "op" && p.op === "not" ? p.args[0] : null;
    if (inner && inner.t === "op" && inner.op === "in" && inner.args[1].t === "op" && inner.args[1].op === "finite") {
      const [x, set] = inner.args;
      for (const e of set.args) {
        const ne = op("not", op("eq", x, e));
        queue.push({ prop: ne, proof: { prop: ne, kind: "decider", label: "definition of a finite set", children: [f.proof] } });
      }
    }
    const k = key(p);
    if (kb.facts.has(k)) continue;
    checkConsistency(kb, f);
    kb.facts.set(k, f);
    if (++steps > FORWARD_LIMIT) break;
    for (const th of kb.theorems) {
      if (!th.forward) continue;
      th.premises.forEach((_, i) => {
        const rn = renamer();
        const prems = th.premises.map(rn);
        const s = unify(prems[i], p, /* @__PURE__ */ new Map());
        if (!s) return;
        const others = prems.filter((_2, j) => j !== i);
        for (const [s2, proofs] of matchPremises(kb, others, s)) {
          const concl = substitute(rn(th.conclusion), s2);
          if (!isGround(concl) || kb.facts.has(key(concl))) continue;
          const ordered = [...proofs.slice(0, i), f.proof, ...proofs.slice(i)];
          queue.push({ prop: concl, proof: { prop: concl, kind: th.admitted ? "admitted" : "thm", label: th.name, children: ordered } });
        }
      });
    }
  }
}
function* solve(kb, goal, s, depth, path, search) {
  if (++search.steps > BACKWARD_BUDGET) return;
  const g = substitute(goal, s);
  const ground = isGround(g);
  const k = key(g);
  if (ground && (search.failed.get(k) ?? -1) >= depth) return;
  let found = false;
  const cutsBefore = search.cuts;
  for (const r of solveGoal(kb, g, s, depth, path, search)) {
    found = true;
    yield r;
  }
  const clean = search.cuts === cutsBefore && search.steps <= BACKWARD_BUDGET;
  if (ground && !found && clean) search.failed.set(k, Math.max(depth, search.failed.get(k) ?? -1));
}
function* solveGoal(kb, g, s, depth, path, search) {
  if (isGround(g)) {
    const d = decide(g);
    if (d) {
      if (d.value) yield [s, deciderProof(g, d.by)];
      return;
    }
    if (g.t === "op" && g.op === "not") {
      const di = decide(g.args[0]);
      if (di && !di.value) {
        yield [s, deciderProof(g, di.by)];
        return;
      }
    }
    const lin = decideLinear(kb, g);
    if (lin) {
      if (lin.value) yield [s, linearProof(g, lin)];
      return;
    }
    const f = kb.facts.get(key(g));
    if (f) {
      yield [s, f.proof];
      return;
    }
  } else {
    for (const f of kb.facts.values()) {
      const u = unify(g, f.prop, s);
      if (u) yield [u, f.proof];
    }
  }
  if (depth <= 0) return;
  const k = key(g);
  if (path.has(k)) {
    search.cuts++;
    return;
  }
  const nextPath = new Set(path).add(k);
  const candidates = [];
  for (const th of kb.theorems) {
    const rn = renamer();
    const concl = rn(th.conclusion);
    const u = unify(concl, g, s);
    if (!u) continue;
    const premises = th.premises.map(rn);
    const free = premises.reduce((n, pr) => n + countVars(substitute(pr, u)), 0);
    candidates.push({ th, concl, premises, u, free });
  }
  candidates.sort((x, y) => x.free - y.free);
  for (const { th, concl, premises, u } of candidates) {
    for (const [s2, proofs] of solveAll(kb, premises, u, depth - 1, nextPath, search)) {
      yield [s2, { prop: substitute(concl, s2), kind: th.admitted ? "admitted" : "thm", label: th.name, children: proofs }];
    }
  }
}
function* solveAll(kb, goals, s, depth, path, search) {
  if (goals.length === 0) {
    yield [s, []];
    return;
  }
  let best = 0;
  let bestScore = Infinity;
  goals.forEach((g, i) => {
    const sg = substitute(g, s);
    const matchesFact = [...kb.facts.values()].some((f) => unify(sg, f.prop, /* @__PURE__ */ new Map()) !== null);
    const score = countVars(sg) * 2 - (matchesFact ? 1 : 0);
    if (score < bestScore) [best, bestScore] = [i, score];
  });
  const rest = goals.filter((_, i) => i !== best);
  for (const [s1, p1] of solve(kb, goals[best], s, depth, path, search)) {
    for (const [s2, others] of solveAll(kb, rest, s1, depth, path, search)) {
      const proofs = [...others];
      proofs.splice(best, 0, p1);
      yield [s2, proofs];
    }
  }
}
function countVars(t, seen = /* @__PURE__ */ new Set()) {
  if (t.t === "var") seen.add(t.name);
  if (t.t === "op") t.args.forEach((a) => countVars(a, seen));
  return seen.size;
}
function prove(kb, prop) {
  const goal = canonical(prop);
  let steps = 0;
  for (let depth = 1; depth <= BACKWARD_DEPTH && steps <= BACKWARD_BUDGET; depth++) {
    const search = { steps, cuts: 0, failed: /* @__PURE__ */ new Map() };
    for (const [, proof] of solve(kb, goal, /* @__PURE__ */ new Map(), depth, /* @__PURE__ */ new Set(), search)) return proof;
    steps = search.steps;
  }
  return null;
}
function negate(a) {
  switch (a.value) {
    case "True":
      return { ...a, value: "False" };
    case "False":
      return { ...a, value: "True" };
    case "Independent":
      return { value: "Independent", witnesses: a.witnesses && { whenTrue: a.witnesses.whenFalse, whenFalse: a.witnesses.whenTrue } };
    default:
      return a;
  }
}
function decideProp(kb, prop) {
  const p = canonical(prop);
  if (p.t === "op") {
    switch (p.op) {
      case "not": {
        const inner = decideProp(kb, p.args[0]);
        const res = negate(inner);
        if (res.proof && res.proof.kind === "decider" && key(res.proof.prop) !== key(p)) {
          const only = res.proof.children.length === 1 ? res.proof.children[0] : null;
          res.proof = only && key(only.prop) === key(p) ? only : { ...res.proof, prop: p };
        }
        return res;
      }
      case "and": {
        const a = decideProp(kb, p.args[0]);
        if (a.value === "False") return a;
        const b = decideProp(kb, p.args[1]);
        if (b.value === "False") return b;
        if (a.value === "True" && b.value === "True") return { value: "True" };
        return independentOrUnknown(kb, p);
      }
      case "or": {
        const a = decideProp(kb, p.args[0]);
        if (a.value === "True") return a;
        const b = decideProp(kb, p.args[1]);
        if (b.value === "True") return b;
        if (a.value === "False" && b.value === "False") return { value: "False" };
        return independentOrUnknown(kb, p);
      }
      case "implies":
        return decideProp(kb, op("or", op("not", p.args[0]), p.args[1]));
    }
  }
  if (isGround(p)) {
    const d = decide(p);
    if (d) return { value: d.value ? "True" : "False", proof: deciderProof(p, d.by) };
    const lin = decideLinear(kb, p);
    if (lin) return { value: lin.value ? "True" : "False", proof: linearProof(p, lin) };
  }
  const proof = prove(kb, p);
  if (proof) return { value: "True", proof };
  const negProof = prove(kb, op("not", p));
  if (negProof) return { value: "False", proof: negProof };
  const trial = kb.clone();
  try {
    assertFact(trial, p, { prop: p, kind: "absurd", label: "assumed, for a proof by contradiction", children: [] });
  } catch (e) {
    if (e instanceof Contradiction) return { value: "False", refutation: e };
    throw e;
  }
  return independentOrUnknown(kb, p);
}
function independentOrUnknown(kb, p) {
  const w = findWitnesses(kb, p);
  return w ? { value: "Independent", witnesses: w } : { value: "Unknown" };
}
function makeTheorem(name, vars, body, forward, admitted) {
  const toVar = (t) => {
    if (t.t === "sym" && vars.includes(t.name)) return { t: "var", name: t.name };
    if (t.t === "op") return { t: "op", op: t.op, args: t.args.map(toVar) };
    return t;
  };
  const b = canonical(toVar(body));
  const flatten = (t) => t.t === "op" && t.op === "and" ? t.args.flatMap(flatten) : [t];
  if (b.t === "op" && b.op === "implies") {
    return { name, premises: flatten(b.args[0]), conclusion: b.args[1], forward, admitted };
  }
  return { name, premises: [], conclusion: b, forward, admitted };
}

// src/core/engine.ts
var S4MError = class extends Error {
};
var Engine = class {
  constructor() {
    this.kb = new KB();
    /** Statements executed so far (empty lines and comments excluded). */
    this.count = 0;
    /** How the current statement is referred to: its number, or its script line. */
    this.at = 0;
  }
  /** Refer to statements by script line ('line') instead of execution number. */
  set references(style) {
    this.kb.refStyle = style;
  }
  /** Number of statements executed so far: the next one will be number count + 1. */
  get executed() {
    return this.count;
  }
  /** Loads a theorem base written in S4M syntax (trusted, not admitted). */
  loadTheorems(source) {
    for (const raw of source.split("\n")) {
      const st = parseStatement(raw);
      if (st.kind === "empty") continue;
      if (st.kind !== "theorem") throw new Error(`Theorem base: only "Theorem" statements are allowed (${raw})`);
      this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, false));
    }
  }
  /**
   * Runs one line; returns the text to print. Throws S4MError for user errors.
   * `line`: its line in a script file, used in messages when references are 'line'.
   */
  async run(source, line) {
    const st = parseStatement(source);
    if (st.kind === "empty") return "";
    this.count++;
    this.at = this.kb.refStyle === "line" && line !== void 0 ? line : this.count;
    const snapshot = this.kb.clone();
    try {
      return await this.execute(st);
    } catch (e) {
      this.kb.restore(snapshot);
      if (e instanceof Contradiction) throw new S4MError(explainContradiction(e));
      if (e instanceof Error) throw new S4MError(e.message);
      throw e;
    }
  }
  async execute(st) {
    switch (st.kind) {
      case "let-in": {
        for (const n of st.names) this.declare(n, "generic", null, null);
        this.checkDeclared(st.set);
        const set = this.resolveOperators(st.set);
        for (const n of st.names) await this.hypothesis(op("in", sym(n), set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          await this.hypothesis(st.cond);
        }
        return `Let ${st.names.join(", ")} \u2208 ${show(set)}${st.cond ? ` such that ${show(st.cond)}` : ""}`;
      }
      case "let-sort":
        this.declare(st.name, "generic", st.sort, null);
        return `Let ${st.name} : ${st.sort}`;
      case "let-def": {
        this.checkDeclared(st.value);
        let value = st.value;
        let shownAs;
        if (containsRounding(st.value)) {
          const e = this.expandDefinitions(st.value);
          await this.checkDomains(e);
          const r = await this.resolveRounding(e);
          if (!containsRounding(r)) {
            value = r;
            shownAs = await this.decimalText(e, r);
          }
        }
        this.declare(st.name, "defined", null, value);
        if (shownAs) this.kb.symbols.get(st.name).shownAs = shownAs;
        return `Let ${st.name} := ${shownAs ?? show(value)}`;
      }
      case "assume":
        this.checkDeclared(st.prop);
        await this.hypothesis(st.prop);
        return `Assume ${show(st.prop)}`;
      case "theorem":
        this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, true));
        return `Theorem ${st.name} admitted (not proved).`;
      case "unset":
        return this.unset(st.name);
      case "query": {
        const a = await this.decide(st.prop);
        return formatAnswer(a);
      }
      case "why": {
        const a = await this.decide(st.prop);
        const asProved = key(canonical(await this.resolveRounding(this.expandDefinitions(st.prop))));
        if (a.proof && key(a.proof.prop) === asProved) a.proof = { ...a.proof, prop: st.prop };
        return explain(a);
      }
      case "eval": {
        this.checkDeclared(st.expr);
        const e = this.expandDefinitions(st.expr);
        await this.checkDomains(e);
        const value = await this.resolveRounding(e);
        const shown = st.expr.t === "sym" ? this.kb.symbols.get(st.expr.name)?.shownAs : void 0;
        if (shown) return shown;
        const decimal = await this.decimalText(e, value);
        if (decimal) return decimal;
        if (containsRounding(value)) return show(value);
        return value.t === "num" ? show(value) : evaluate(value);
      }
      case "factor":
        if (st.field !== "Q" && st.field !== "R" && st.field !== "C") throw new S4MError("factor: field \u211A, \u211D or \u2102 expected");
        return factorOver(st.expr, st.field);
      case "empty":
        return "";
    }
  }
  // ---------------------------------------------------------------- helpers
  declare(name, kind, sort, value) {
    const prev = this.kb.symbols.get(name);
    if (prev) throw new S4MError(`${name} is already declared (${formatRefs(this.kb.refStyle, [prev.at])})`);
    this.kb.symbols.set(name, { name, kind, sort, value, order: this.count, at: this.at });
  }
  checkDeclared(t) {
    for (const n of symbolsOf(t)) {
      if (!this.kb.symbols.has(n)) throw new S4MError(`${n} is not declared`);
    }
  }
  expandDefinitions(t) {
    const values = /* @__PURE__ */ new Map();
    for (const s of this.kb.symbols.values()) if (s.kind === "defined" && s.value) values.set(s.name, s.value);
    let e = t;
    for (let prev = ""; values.size && key(e) !== prev; ) {
      prev = key(e);
      e = replaceSymbols(e, values);
    }
    return this.resolveOperators(e);
  }
  /**
   * Operators whose meaning depends on their operands: a - b between two sets
   * is the set difference a ∖ b. A set on one side only is a non-sense.
   */
  resolveOperators(t) {
    if (t.t !== "op") return t;
    const args = t.args.map((a) => this.resolveOperators(a));
    if (t.op === "sub") {
      const [l, r] = args.map((a) => this.isSet(a));
      if (l && r) return op("setminus", args[0], args[1]);
      if (l || r) throw new S4MError(`Non-sense: ${show(t)} subtracts a number and a set`);
    }
    if (["union", "inter", "setminus"].includes(t.op) && !args.every((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} needs two sets`);
    }
    return { t: "op", op: t.op, args };
  }
  /** Whether a term denotes a set: a set construct, or an object declared as one. */
  isSet(t) {
    if (t.t === "set") return true;
    if (t.t === "op") return ["icc", "ioo", "ico", "ioc", "finite", "Pow", "FA", "Fun", "setminus", "union", "inter"].includes(t.op);
    if (t.t !== "sym") return false;
    const info = this.kb.symbols.get(t.name);
    if (info?.sort === "Set") return true;
    if (info?.kind === "defined" && info.value) return this.isSet(info.value);
    return this.kb.hyps.some((h) => h.prop.t === "op" && h.prop.op === "in" && h.prop.args[0].t === "sym" && h.prop.args[0].name === t.name && h.prop.args[1].t === "op" && h.prop.args[1].op === "Pow");
  }
  /**
   * Primitive functions are maps with a domain: evaluating outside it is an
   * error, and so is not being able to prove that the argument is inside.
   */
  async checkDomains(t) {
    if (t.t !== "op") return;
    for (const a2 of t.args) await this.checkDomains(a2);
    const [a, b] = t.args;
    if (t.op === "fn:sqrt") {
      await this.require(op("le", num(0n), a), `\u221A needs ${show(a)} \u2265 0`, async () => isGround(a) && a.t === "num" ? ` In \u2102, the numbers whose square is ${show(a)} are ${await complexSquareRoots(a)}.` : "");
    }
    if (t.op === "fn:ln") await this.require(op("lt", num(0n), a), `ln needs ${show(a)} > 0`);
    if (t.op === "fn:approx") {
      this.positiveInteger(b, "approx: number of significant digits", 1);
      const generic = [...symbolsOf(a)];
      if (generic.length) throw new S4MError(`approx: a closed expression is expected (${generic.join(", ")} has no value)`);
    }
    if (isRounding(t) && t.op !== "fn:approx") {
      this.places(b, t.op.slice(3));
      if (symbolsOf(a).size > 0) await this.require(op("in", a, { t: "set", name: "R" }), `${t.op.slice(3)} needs ${show(a)} \u2208 \u211D`);
    }
    if (t.op === "div") await this.require(op("neq", b, num(0n)), `division needs ${show(b)} \u2260 0`);
  }
  /** Replaces every rounding of a closed expression by its exact value (a rational). */
  async resolveRounding(t) {
    if (t.t !== "op") return t;
    const args = await Promise.all(t.args.map((a) => this.resolveRounding(a)));
    const node = fold({ t: "op", op: t.op, args });
    if (node.t === "op" && node.op === "fn:approx" && symbolsOf(args[0]).size === 0) {
      return fold((await approximateExact(args[0], this.positiveInteger(args[1], "approx: number of significant digits", 1))).value);
    }
    if (isRounding(node) && symbolsOf(args[0]).size === 0) {
      const kind = node.op.slice(3);
      return fold(await roundExact(args[0], kind, this.places(args[1], kind)));
    }
    return node;
  }
  /**
   * The decimal form of a computed rounding at top level: round(√2, 3) → 1.414,
   * approx(π) → 3.141592654 (trailing zeros dropped). Undefined otherwise.
   */
  async decimalText(e, value) {
    if (value.t !== "num" || e.t !== "op") return void 0;
    if (e.op === "fn:approx") {
      const { places } = await approximateExact(e.args[0], this.positiveInteger(e.args[1], "approx: number of significant digits", 1));
      const text = formatDecimal(value, places);
      return text.includes(".") ? text.replace(/\.?0+$/, "") : text;
    }
    if (isRounding(e)) return formatDecimal(value, this.places(e.args[1], e.op.slice(3)));
    return void 0;
  }
  places(t, fn) {
    return this.positiveInteger(t, `${fn}: number of decimal places`, 0);
  }
  positiveInteger(t, what, min2) {
    const MAX = 1e3;
    if (t.t !== "num" || t.q !== 1n || t.p < BigInt(min2) || t.p > BigInt(MAX)) {
      throw new S4MError(`${what} must be an integer between ${min2} and ${MAX} (got ${show(t)})`);
    }
    return Number(t.p);
  }
  async require(prop, need, hint) {
    const a = decideProp(this.kb, prop);
    if (a.value === "True") return;
    const extra = a.value === "False" && hint ? await hint() : "";
    throw new S4MError(a.value === "False" ? `${need}, which is false.${extra}` : `${need}, which is not proved.`);
  }
  async hypothesis(prop) {
    const e = this.expandDefinitions(prop);
    const p = containsRounding(e) ? await this.resolveRounding(e) : e;
    this.kb.hyps.push({ prop: p, at: this.at });
    const label = `hypothesis, ${formatRefs(this.kb.refStyle, [this.at])}`;
    assertFact(this.kb, p, { prop: p, kind: "hyp", label, children: this.definitionsUsed(prop), at: this.at });
  }
  async decide(prop) {
    this.checkDeclared(prop);
    let p = this.expandDefinitions(prop);
    await this.checkDomains(p);
    p = await this.resolveRounding(p);
    let answer = decideProp(this.kb, p);
    if (answer.value === "Unknown") answer = await this.decideByAlgebra(p) ?? answer;
    const defs = this.definitionsUsed(prop);
    if (answer.proof && defs.length) {
      const known = new Set(answer.proof.children.map((c) => key(c.prop)));
      const extra = defs.filter((d) => !known.has(key(d.prop)));
      answer = { ...answer, proof: { ...answer.proof, children: [...answer.proof.children, ...extra] } };
    }
    return answer;
  }
  /**
   * The definitions a term relies on, as proof steps: with a := 42 and
   * b := a + 1, the term b - 1 uses "b = a + 1" and "a = 42".
   */
  definitionsUsed(t) {
    const proofs = [];
    const seen = /* @__PURE__ */ new Set();
    const visit = (u) => {
      for (const name of symbolsOf(u)) {
        const s = this.kb.symbols.get(name);
        if (seen.has(name) || s?.kind !== "defined" || !s.value) continue;
        seen.add(name);
        const prop = op("eq", sym(name), s.value);
        proofs.push({ prop, kind: "hyp", label: `definition, ${formatRefs(this.kb.refStyle, [s.at])}`, children: [], at: s.at });
        visit(s.value);
      }
    };
    visit(t);
    return proofs;
  }
  /**
   * An equality the engine could not settle: if Giac simplifies the
   * difference of both sides to 0, it is an identity, hence True (or False
   * for ≠). A difference Giac does not reduce to 0 proves nothing.
   */
  async decideByAlgebra(p) {
    const c = canonical(p);
    const negated = c.t === "op" && c.op === "not";
    const eq = negated ? c.args[0] : c;
    if (eq.t !== "op" || eq.op !== "eq") return null;
    const [l, r] = eq.args;
    if (!await differenceIsZero(l, r)) return null;
    const proof = { prop: eq, kind: "decider", label: "computer algebra (Giac): the difference simplifies to 0", children: [] };
    return { value: negated ? "False" : "True", proof };
  }
  unset(name) {
    if (!this.kb.symbols.has(name)) throw new S4MError(`${name} is not declared`);
    const removed = /* @__PURE__ */ new Set([name]);
    for (let changed = true; changed; ) {
      changed = false;
      for (const h of this.kb.hyps) {
        const syms = [...symbolsOf(h.prop)];
        if (syms.some((s) => removed.has(s))) {
          for (const s of syms) if (!removed.has(s) && this.kb.symbols.get(s)?.kind === "generic" && this.declaredAfter(s, name)) {
            removed.add(s);
            changed = true;
          }
        }
      }
    }
    const mentions = (t) => [...symbolsOf(t)].some((s) => removed.has(s));
    for (const n of removed) this.kb.symbols.delete(n);
    this.kb.hyps = this.kb.hyps.filter((h) => !mentions(h.prop));
    for (const [k, f] of this.kb.facts) if (mentions(f.prop) || proofMentions(f.proof, mentions)) this.kb.facts.delete(k);
    return `Removed: ${[...removed].join(", ")}`;
  }
  declaredAfter(s, root) {
    return (this.kb.symbols.get(s)?.order ?? 0) >= (this.kb.symbols.get(root)?.order ?? 0);
  }
};
function isRounding(t) {
  return t.t === "op" && (t.op === "fn:round" || t.op === "fn:floor" || t.op === "fn:ceil" || t.op === "fn:approx");
}
function containsRounding(t) {
  if (t.t !== "op") return false;
  return t.args.some(containsRounding) || isRounding(t);
}
function proofMentions(p, mentions) {
  return mentions(p.prop) || p.children.some((c) => proofMentions(c, mentions));
}
function formatAnswer(a) {
  if (a.value === "Independent" && a.witnesses) {
    const fmt = (m) => [...m].map(([k, v]) => `${k} = ${show(v)}`).join(", ");
    return `Independent \u2014 true for ${fmt(a.witnesses.whenTrue)}, false for ${fmt(a.witnesses.whenFalse)}`;
  }
  return a.value;
}
function explain(a) {
  if (a.proof) return `${a.value}
${renderProof(a.proof)}`;
  if (a.refutation) {
    const c = a.refutation;
    return `${a.value}, by contradiction: assuming it yields ${show(c.fact.prop)}, ${c.reason}.
${renderProof(c.fact.proof)}`;
  }
  if (a.value === "Independent") return `${formatAnswer(a)}
The hypotheses do not settle it.`;
  return `${a.value}
No proof or refutation found with the available theorems.`;
}
function explainContradiction(c) {
  return `Contradiction: ${show(c.fact.prop)}, ${c.reason}. Nothing was added to the context.
${renderProof(c.fact.proof)}`;
}
var KIND_LABEL = {
  hyp: (p) => p.label,
  thm: (p) => `theorem ${p.label}`,
  admitted: (p) => `theorem ${p.label} \u2014 ADMITTED`,
  decider: (p) => p.label,
  absurd: (p) => p.label
};
function renderProof(p, prefix = "", last = true, root = true) {
  const head = root ? "" : `${prefix}${last ? "\u2514\u2500 " : "\u251C\u2500 "}`;
  const line = `${head}${show(p.prop)}   [${KIND_LABEL[p.kind](p)}]`;
  const childPrefix = root ? "" : prefix + (last ? "   " : "\u2502  ");
  return [line, ...p.children.map((c, i) => renderProof(c, childPrefix, i === p.children.length - 1, false))].join("\n");
}

// src/cas/giac-node.ts
var import_node_fs = require("node:fs");
var import_node_module = require("node:module");
var import_node_path = require("node:path");
function giacDir() {
  return process.env.S4M_GIAC_DIR ?? (0, import_node_path.join)(__dirname, "giac");
}
function useNodeGiac() {
  setGiacProvider(
    () => startGiac((0, import_node_fs.readFileSync)((0, import_node_path.join)(giacDir(), "giac.wasm")), () => {
      (0, import_node_module.createRequire)(__filename)((0, import_node_path.join)(giacDir(), "giac.cjs"));
    })
  );
}

// theorems/base.s4m
var base_default = '# Prototype theorem base, written in S4M syntax.\n# "(forward)": cheap rule, applied as soon as a fact arrives.\n\n# ----- Sets\nTheorem powerset_member (forward): \u2200 E, S, E \u2208 \u{1D4AB}(S) \u21D2 E \u2282 S\nTheorem member_subset (forward): \u2200 x, E, S, x \u2208 E \u2227 E \u2282 S \u21D2 x \u2208 S\nTheorem subset_trans (forward): \u2200 A, B, C, A \u2282 B \u2227 B \u2282 C \u21D2 A \u2282 C\n\n# ----- Maps\nTheorem image_in_codomain (forward): \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u21D2 f(A) \u2282 B\nTheorem bounded_image: \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u2227 f(A) is bounded \u21D2 f is bounded\n\n# ----- Topology of \u211D\nTheorem compact_segment: \u2200 a, b, a \u2208 \u211D \u2227 b \u2208 \u211D \u2227 a \u2264 b \u21D2 [a, b] is compact\nTheorem continuous_image_compact: \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u2227 f is continuous \u2227 A is compact \u21D2 f(A) is compact\nTheorem compact_bounded: \u2200 S, S \u2282 \u211D \u2227 S is compact \u21D2 S is bounded\n\n# ----- Order of \u211D\n# Transitivity, x < y \u21D2 x \u2264 y, x < y \u21D2 x \u2260 y\u2026 are not theorems: linear arithmetic\n# decides them (src/core/linear.ts). Only facts it cannot compute are stated here,\n# as forward rules so that it can use them.\nTheorem nat_nonneg (forward): \u2200 n, n \u2208 \u2115 \u21D2 0 \u2264 n\nTheorem sq_nonneg (forward): \u2200 a, a \u2208 \u211D \u21D2 0 \u2264 a^2\n\n# ----- Set operations\nTheorem setminus_left (forward): \u2200 x, A, B, x \u2208 A \u2216 B \u21D2 x \u2208 A\nTheorem setminus_right (forward): \u2200 x, A, B, x \u2208 A \u2216 B \u21D2 \xAC(x \u2208 B)\nTheorem setminus_intro: \u2200 x, A, B, x \u2208 A \u2227 \xAC(x \u2208 B) \u21D2 x \u2208 A \u2216 B\nTheorem inter_left (forward): \u2200 x, A, B, x \u2208 A \u2229 B \u21D2 x \u2208 A\nTheorem inter_right (forward): \u2200 x, A, B, x \u2208 A \u2229 B \u21D2 x \u2208 B\nTheorem inter_intro: \u2200 x, A, B, x \u2208 A \u2227 x \u2208 B \u21D2 x \u2208 A \u2229 B\nTheorem union_left: \u2200 x, A, B, x \u2208 A \u21D2 x \u2208 A \u222A B\nTheorem union_right: \u2200 x, A, B, x \u2208 B \u21D2 x \u2208 A \u222A B\n';

// src/core/setup.ts
function newEngine() {
  const e = new Engine();
  e.loadTheorems(base_default);
  return e;
}

// src/cli/main.ts
async function runLine(engine, line, lineNumber) {
  try {
    return await engine.run(line, lineNumber);
  } catch (e) {
    if (e instanceof S4MError || e instanceof S4MSyntaxError) return `Error: ${e.message}`;
    throw e;
  }
}
async function main() {
  useNodeGiac();
  const engine = newEngine();
  const file = process.argv[2];
  if (file) {
    engine.references = "line";
    const lines = (0, import_node_fs2.readFileSync)(file, "utf8").split("\n");
    for (const [i, line] of lines.entries()) {
      if (!line.trim()) continue;
      const out = await runLine(engine, line, i + 1);
      console.log(`${String(i + 1).padStart(4)}| ${line}`);
      if (out) console.log(out.replace(/^/gm, "      "));
    }
    return;
  }
  console.log("Solve4Me \u2014 prototype. Ctrl+D to quit.");
  const rl = (0, import_node_readline.createInterface)({ input: process.stdin, output: process.stdout });
  const prompt = () => {
    rl.setPrompt(`[${engine.executed + 1}] s4m> `);
    rl.prompt();
  };
  prompt();
  for await (const line of rl) {
    const out = await runLine(engine, line);
    if (out) console.log(out);
    prompt();
  }
}
void main();
