"use strict";

// src/cli/main.ts
var import_node_fs2 = require("node:fs");
var import_node_readline = require("node:readline");

// src/cas/giac.ts
var import_node_fs = require("node:fs");
var import_node_module = require("node:module");
var import_node_path = require("node:path");

// src/core/terms.ts
function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}
function num(p, q = 1n) {
  if (q === 0n) throw new Error("Division par z\xE9ro");
  if (q < 0n) {
    p = -p;
    q = -q;
  }
  const g = gcd(p, q) || 1n;
  return { t: "num", p: p / g, q: q / g };
}
var op = (o, ...args) => ({ t: "op", op: o, args });
var sym = (name) => ({ t: "sym", name });
function fold(t) {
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
        return num(n[0].p * n[1].q, n[0].q * n[1].p);
      case "neg":
        return num(-n[0].p, n[0].q);
      case "pow":
        if (n[1].q === 1n && n[1].p >= 0n) return num(n[0].p ** n[1].p, n[0].q ** n[1].p);
    }
  }
  return { t: "op", op: t.op, args };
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
var PREC = { implies: 1, or: 2, and: 3, not: 4, add: 6, sub: 6, mul: 7, div: 7, neg: 8, pow: 9 };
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
        case "not":
          return `\xAC${wrap(a[0], 5)}`;
        case "and":
          return `${wrap(a[0], 3)} \u2227 ${wrap(a[1], 3)}`;
        case "or":
          return `${wrap(a[0], 2)} \u2228 ${wrap(a[1], 2)}`;
        case "implies":
          return `${wrap(a[0], 2)} \u21D2 ${wrap(a[1], 1)}`;
        case "add":
          return `${wrap(a[0], 6)} + ${wrap(a[1], 7)}`;
        case "sub":
          return `${wrap(a[0], 6)} \u2212 ${wrap(a[1], 7)}`;
        case "mul":
          return `${wrap(a[0], 7)}\xB7${wrap(a[1], 8)}`;
        case "div":
          return `${wrap(a[0], 7)}/${wrap(a[1], 8)}`;
        case "neg":
          return `\u2212${wrap(a[0], 8)}`;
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
      }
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

// src/cas/giac.ts
var giacPromise = null;
function vendorDir() {
  return process.env.S4M_VENDOR ?? (0, import_node_path.join)(__dirname, "..", "vendor");
}
function loadGiac() {
  return new Promise((resolve) => {
    const g = globalThis;
    g.window ?? (g.window = globalThis);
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
      wasmBinary: (0, import_node_fs.readFileSync)((0, import_node_path.join)(vendorDir(), "giac.wasm")),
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
    (0, import_node_module.createRequire)(__filename)((0, import_node_path.join)(vendorDir(), "giac.iife.cjs"));
  });
}
function giac() {
  giacPromise ?? (giacPromise = loadGiac());
  return giacPromise;
}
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
      }
    }
  }
  throw new Error(`Non traduisible pour Giac : ${show(t)}`);
}
function fromGiac(s) {
  return s.replace(/s4m_/g, "").replace(/sqrt\(([^()]+)\)/g, "\u221A$1").replace(/\*/g, "\xB7").replace(/\(-i\)/g, "(\u2212i)");
}
function variablesOf(t, out = /* @__PURE__ */ new Set()) {
  if (t.t === "sym") out.add(t.name);
  if (t.t === "op") t.args.forEach((a) => variablesOf(a, out));
  return out;
}
async function factorOver(expr, field) {
  const vars = [...variablesOf(expr)];
  if (vars.length !== 1) throw new Error("factor : un polyn\xF4me \xE0 une seule variable est attendu");
  const ev = await giac();
  const x = `s4m_${vars[0]}`;
  const p = toGiac(expr);
  const giacError = (r) => /error|Error|undef/.test(r);
  if (field === "C") {
    const r = ev(`cfactor(${p})`);
    if (giacError(r)) throw new Error(`Giac : ${r}`);
    return fromGiac(r);
  }
  const list = ev(`factors(${p})`);
  if (giacError(list)) throw new Error(`Giac : ${list}`);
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
  "forward"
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
peg$SyntaxError.prototype.format = function(sources) {
  var str = "Error: " + this.message;
  if (this.location) {
    var src = null;
    var k;
    for (k = 0; k < sources.length; k++) {
      if (sources[k].source === this.location.source) {
        src = sources[k].text.split(/\r\n|\n|\r/g);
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
  var peg$c44 = "^";
  var peg$c45 = "\u{1D4AB}";
  var peg$c46 = "Pow";
  var peg$c47 = "\u{1D4D5}_A";
  var peg$c48 = "App";
  var peg$c49 = "\u{1D4D5}";
  var peg$c50 = "Fun";
  var peg$c51 = "{";
  var peg$c52 = "}";
  var peg$c53 = "\u2192";
  var peg$c54 = "->";
  var peg$c55 = "\u2115";
  var peg$c56 = "NN";
  var peg$c57 = "\u2124";
  var peg$c58 = "ZZ";
  var peg$c59 = "\u211A";
  var peg$c60 = "QQ";
  var peg$c61 = "\u211D";
  var peg$c62 = "RR";
  var peg$c63 = "\u2102";
  var peg$c64 = "CC";
  var peg$r0 = /^[^\n]/;
  var peg$r1 = /^[\u2282\u2286]/;
  var peg$r2 = /^[+\u2212\-]/;
  var peg$r3 = /^[*\/\xB7]/;
  var peg$r4 = /^[\-\u2212]/;
  var peg$r5 = /^[[\]]/;
  var peg$r6 = /^[0-9]/;
  var peg$r7 = /^[a-zA-Z]/;
  var peg$r8 = /^[a-zA-Z0-9_']/;
  var peg$r9 = /^[ \t]/;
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
  var peg$e46 = peg$classExpectation(["+", "\u2212", "-"], false, false);
  var peg$e47 = peg$classExpectation(["*", "/", "\xB7"], false, false);
  var peg$e48 = peg$classExpectation(["-", "\u2212"], false, false);
  var peg$e49 = peg$literalExpectation("^", false);
  var peg$e50 = peg$literalExpectation("\u{1D4AB}", false);
  var peg$e51 = peg$literalExpectation("Pow", false);
  var peg$e52 = peg$literalExpectation("\u{1D4D5}_A", false);
  var peg$e53 = peg$literalExpectation("App", false);
  var peg$e54 = peg$literalExpectation("\u{1D4D5}", false);
  var peg$e55 = peg$literalExpectation("Fun", false);
  var peg$e56 = peg$literalExpectation("{", false);
  var peg$e57 = peg$literalExpectation("}", false);
  var peg$e58 = peg$literalExpectation("\u2192", false);
  var peg$e59 = peg$literalExpectation("->", false);
  var peg$e60 = peg$classExpectation(["[", "]"], false, false);
  var peg$e61 = peg$literalExpectation("\u2115", false);
  var peg$e62 = peg$literalExpectation("NN", false);
  var peg$e63 = peg$literalExpectation("\u2124", false);
  var peg$e64 = peg$literalExpectation("ZZ", false);
  var peg$e65 = peg$literalExpectation("\u211A", false);
  var peg$e66 = peg$literalExpectation("QQ", false);
  var peg$e67 = peg$literalExpectation("\u211D", false);
  var peg$e68 = peg$literalExpectation("RR", false);
  var peg$e69 = peg$literalExpectation("\u2102", false);
  var peg$e70 = peg$literalExpectation("CC", false);
  var peg$e71 = peg$classExpectation([["0", "9"]], false, false);
  var peg$e72 = peg$classExpectation([["a", "z"], ["A", "Z"]], false, false);
  var peg$e73 = peg$classExpectation([["a", "z"], ["A", "Z"], ["0", "9"], "_", "'"], false, false);
  var peg$e74 = peg$classExpectation([" ", "	"], false, false);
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
  var peg$f10 = function(l, r) {
    return r ? op2("implies", l, r) : l;
  };
  var peg$f11 = function(h, r) {
    return ["or", r];
  };
  var peg$f12 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f13 = function(h, r) {
    return ["and", r];
  };
  var peg$f14 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f15 = function(p) {
    return op2("not", p);
  };
  var peg$f16 = function(p) {
    return p;
  };
  var peg$f17 = function(l, o, r) {
    return op2(o, l, r);
  };
  var peg$f18 = function(t, p) {
    return op2("is:" + p, t);
  };
  var peg$f19 = function() {
    return "notin";
  };
  var peg$f20 = function() {
    return "in";
  };
  var peg$f21 = function() {
    return "subset";
  };
  var peg$f22 = function() {
    return "le";
  };
  var peg$f23 = function() {
    return "ge";
  };
  var peg$f24 = function() {
    return "neq";
  };
  var peg$f25 = function() {
    return "lt";
  };
  var peg$f26 = function() {
    return "gt";
  };
  var peg$f27 = function() {
    return "eq";
  };
  var peg$f28 = function(h, o, r) {
    return [o === "+" ? "add" : "sub", r];
  };
  var peg$f29 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f30 = function(h, o, r) {
    return [o === "/" ? "div" : "mul", r];
  };
  var peg$f31 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f32 = function(u) {
    return op2("neg", u);
  };
  var peg$f33 = function(b, e) {
    return op2("pow", b, e);
  };
  var peg$f34 = function(head, calls) {
    return calls.reduce((f, args) => op2("apply", f, ...args), head);
  };
  var peg$f35 = function(e) {
    return op2("Pow", e);
  };
  var peg$f36 = function(a, b) {
    return op2("FA", a, b);
  };
  var peg$f37 = function(a, b) {
    return op2("Fun", a, b);
  };
  var peg$f38 = function(items) {
    return op2("finite", ...items ?? []);
  };
  var peg$f39 = function(t) {
    return t;
  };
  var peg$f40 = function(name) {
    return { t: "sym", name };
  };
  var peg$f41 = function(o, a, b, c) {
    const kind = (o === "[" ? "c" : "o") + (c === "]" ? "c" : "o");
    return op2("i" + kind, a, b);
  };
  var peg$f42 = function() {
    return { t: "set", name: "N" };
  };
  var peg$f43 = function() {
    return { t: "set", name: "Z" };
  };
  var peg$f44 = function() {
    return { t: "set", name: "Q" };
  };
  var peg$f45 = function() {
    return { t: "set", name: "R" };
  };
  var peg$f46 = function() {
    return { t: "set", name: "C" };
  };
  var peg$f47 = function(d) {
    return { t: "num", p: BigInt(d), q: 1n };
  };
  var peg$f48 = function(h, t) {
    return [h, ...t];
  };
  var peg$f49 = function(h, t) {
    return [h, ...t];
  };
  var peg$f50 = function(name) {
    return KEYWORDS.has(name);
  };
  var peg$f51 = function(name) {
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
      s0 = peg$f10(s1, s2);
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
          s3 = peg$f11(s1, s7);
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
            s3 = peg$f11(s1, s7);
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
      s0 = peg$f12(s1, s2);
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
          s3 = peg$f13(s1, s7);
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
            s3 = peg$f13(s1, s7);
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
      s0 = peg$f14(s1, s2);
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
        s0 = peg$f15(s3);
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
          s0 = peg$f16(s3);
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
          s0 = peg$f17(s1, s3, s5);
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
                s0 = peg$f18(s1, s5);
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
      s1 = peg$f19();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      s1 = peg$parseIn();
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f20();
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
          s1 = peg$f21();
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
            s1 = peg$f22();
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
              s1 = peg$f23();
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
                s1 = peg$f24();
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
                  s1 = peg$f25();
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
                    s1 = peg$f26();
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
                        s0 = peg$f27();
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
      s5 = input.charAt(peg$currPos);
      if (peg$r2.test(s5)) {
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e46);
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseMultiplicative();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f28(s1, s5, s7);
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
        s5 = input.charAt(peg$currPos);
        if (peg$r2.test(s5)) {
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e46);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseMultiplicative();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f28(s1, s5, s7);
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
      s0 = peg$f29(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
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
      s5 = input.charAt(peg$currPos);
      if (peg$r3.test(s5)) {
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e47);
        }
      }
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseUnary();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f30(s1, s5, s7);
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
        s5 = input.charAt(peg$currPos);
        if (peg$r3.test(s5)) {
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e47);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseUnary();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f30(s1, s5, s7);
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
      s0 = peg$f31(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseUnary() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r4.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e48);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseUnary();
      if (s3 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f32(s3);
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
        s3 = peg$c44;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e49);
        }
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        s5 = peg$parseUnary();
        if (s5 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f33(s1, s5);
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
      s0 = peg$f34(s1, s2);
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
      s0 = peg$parseInterval();
      if (s0 === peg$FAILED) {
        s0 = peg$parseSetConst();
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          if (input.substr(peg$currPos, 2) === peg$c45) {
            s1 = peg$c45;
            peg$currPos += 2;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e50);
            }
          }
          if (s1 === peg$FAILED) {
            s1 = peg$currPos;
            if (input.substr(peg$currPos, 3) === peg$c46) {
              s2 = peg$c46;
              peg$currPos += 3;
            } else {
              s2 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e51);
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
                  s0 = peg$f35(s5);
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
            if (input.substr(peg$currPos, 4) === peg$c47) {
              s1 = peg$c47;
              peg$currPos += 4;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e52);
              }
            }
            if (s1 === peg$FAILED) {
              s1 = peg$currPos;
              if (input.substr(peg$currPos, 3) === peg$c48) {
                s2 = peg$c48;
                peg$currPos += 3;
              } else {
                s2 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e53);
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
                        s0 = peg$f36(s5, s9);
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
              if (input.substr(peg$currPos, 2) === peg$c49) {
                s1 = peg$c49;
                peg$currPos += 2;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e54);
                }
              }
              if (s1 === peg$FAILED) {
                s1 = peg$currPos;
                if (input.substr(peg$currPos, 3) === peg$c50) {
                  s2 = peg$c50;
                  peg$currPos += 3;
                } else {
                  s2 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e55);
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
                          s0 = peg$f37(s5, s9);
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
                  s1 = peg$c51;
                  peg$currPos++;
                } else {
                  s1 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e56);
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
                    s5 = peg$c52;
                    peg$currPos++;
                  } else {
                    s5 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e57);
                    }
                  }
                  if (s5 !== peg$FAILED) {
                    peg$savedPos = s0;
                    s0 = peg$f38(s3);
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
                        s0 = peg$f39(s3);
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
                      s1 = peg$f40(s1);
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
    return s0;
  }
  function peg$parseArrow() {
    var s0;
    if (input.charCodeAt(peg$currPos) === 8594) {
      s0 = peg$c53;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e58);
      }
    }
    if (s0 === peg$FAILED) {
      if (input.substr(peg$currPos, 2) === peg$c54) {
        s0 = peg$c54;
        peg$currPos += 2;
      } else {
        s0 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e59);
        }
      }
    }
    return s0;
  }
  function peg$parseInterval() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r5.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e60);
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
            if (peg$r5.test(s9)) {
              peg$currPos++;
            } else {
              s9 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e60);
              }
            }
            if (s9 !== peg$FAILED) {
              peg$savedPos = s0;
              s0 = peg$f41(s1, s3, s7, s9);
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
      s1 = peg$c55;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e61);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 2) === peg$c56) {
        s2 = peg$c56;
        peg$currPos += 2;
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
      peg$savedPos = s0;
      s1 = peg$f42();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 8484) {
        s1 = peg$c57;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e63);
        }
      }
      if (s1 === peg$FAILED) {
        s1 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c58) {
          s2 = peg$c58;
          peg$currPos += 2;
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
        peg$savedPos = s0;
        s1 = peg$f43();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8474) {
          s1 = peg$c59;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e65);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 2) === peg$c60) {
            s2 = peg$c60;
            peg$currPos += 2;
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
          peg$savedPos = s0;
          s1 = peg$f44();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 8477) {
            s1 = peg$c61;
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e67);
            }
          }
          if (s1 === peg$FAILED) {
            s1 = peg$currPos;
            if (input.substr(peg$currPos, 2) === peg$c62) {
              s2 = peg$c62;
              peg$currPos += 2;
            } else {
              s2 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e68);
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
            s1 = peg$f45();
          }
          s0 = s1;
          if (s0 === peg$FAILED) {
            s0 = peg$currPos;
            if (input.charCodeAt(peg$currPos) === 8450) {
              s1 = peg$c63;
              peg$currPos++;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e69);
              }
            }
            if (s1 === peg$FAILED) {
              s1 = peg$currPos;
              if (input.substr(peg$currPos, 2) === peg$c64) {
                s2 = peg$c64;
                peg$currPos += 2;
              } else {
                s2 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e70);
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
              s1 = peg$f46();
            }
            s0 = s1;
          }
        }
      }
    }
    return s0;
  }
  function peg$parseNumber() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = peg$currPos;
    s2 = [];
    s3 = input.charAt(peg$currPos);
    if (peg$r6.test(s3)) {
      peg$currPos++;
    } else {
      s3 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e71);
      }
    }
    if (s3 !== peg$FAILED) {
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = input.charAt(peg$currPos);
        if (peg$r6.test(s3)) {
          peg$currPos++;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e71);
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
      peg$savedPos = s0;
      s1 = peg$f47(s1);
    }
    s0 = s1;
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
      s0 = peg$f48(s1, s2);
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
      s0 = peg$f49(s1, s2);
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
    if (peg$r7.test(s3)) {
      peg$currPos++;
    } else {
      s3 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e72);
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
      s2 = peg$f50(s1);
      if (s2) {
        s2 = peg$FAILED;
      } else {
        s2 = void 0;
      }
      if (s2 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f51(s1);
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
    if (peg$r8.test(s0)) {
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e73);
      }
    }
    return s0;
  }
  function peg$parse_() {
    var s0, s1;
    s0 = [];
    s1 = input.charAt(peg$currPos);
    if (peg$r9.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e74);
      }
    }
    while (s1 !== peg$FAILED) {
      s0.push(s1);
      s1 = input.charAt(peg$currPos);
      if (peg$r9.test(s1)) {
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e74);
        }
      }
    }
    return s0;
  }
  function peg$parse__() {
    var s0, s1;
    s0 = [];
    s1 = input.charAt(peg$currPos);
    if (peg$r9.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e74);
      }
    }
    if (s1 !== peg$FAILED) {
      while (s1 !== peg$FAILED) {
        s0.push(s1);
        s1 = input.charAt(peg$currPos);
        if (peg$r9.test(s1)) {
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e74);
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
      throw new S4MSyntaxError(`Syntaxe non reconnue (colonne ${col}) : \xAB ${line.slice(col - 1, col + 20)} \xBB`);
    }
    throw e;
  }
}

// src/core/kb.ts
var KB = class _KB {
  constructor() {
    this.facts = /* @__PURE__ */ new Map();
    this.symbols = /* @__PURE__ */ new Map();
    this.theorems = [];
    /** User hypotheses (memberships, "such that", Assume), used to look for examples. */
    this.hyps = [];
  }
  clone() {
    const k = new _KB();
    k.facts = new Map(this.facts);
    k.symbols = new Map(this.symbols);
    k.theorems = [...this.theorems];
    k.hyps = [...this.hyps];
    return k;
  }
  restore(from) {
    this.facts = from.facts;
    this.symbols = from.symbols;
    this.theorems = from.theorems;
    this.hyps = from.hyps;
  }
};

// src/core/deciders.ts
var isNum = (t) => t.t === "num";
function cmp(a, b) {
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
    case "lt":
      return isNum(a) && isNum(b) ? { value: cmp(a, b) < 0, by: "calcul exact" } : null;
    case "le":
      return isNum(a) && isNum(b) ? { value: cmp(a, b) <= 0, by: "calcul exact" } : null;
    case "eq":
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) === 0, by: "calcul exact" };
      return key(a) === key(b) ? { value: true, by: "identit\xE9" } : null;
    case "in":
      if (isNum(a) && b.t === "set") return { value: numIn(a, b.name), by: `d\xE9finition de ${"\u2115\u2124\u211A\u211D\u2102"[ORDER.indexOf(b.name)]}` };
      if (isNum(a) && b.t === "op" && INTERVAL_OPS.includes(b.op) && isNum(b.args[0]) && isNum(b.args[1])) {
        const lo = cmp(a, b.args[0]);
        const hi = cmp(a, b.args[1]);
        const okLo = b.op === "icc" || b.op === "ico" ? lo >= 0 : lo > 0;
        const okHi = b.op === "icc" || b.op === "ioc" ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: "calcul exact" };
      }
      if (b.t === "op" && b.op === "finite" && b.args.every(isNum) && isNum(a)) {
        return { value: b.args.some((e) => cmp(a, e) === 0), by: "calcul exact" };
      }
      return null;
    case "subset":
      if (a.t === "set" && b.t === "set") {
        return { value: ORDER.indexOf(a.name) <= ORDER.indexOf(b.name), by: "\u2115 \u2282 \u2124 \u2282 \u211A \u2282 \u211D \u2282 \u2102" };
      }
      if (a.t === "op" && INTERVAL_OPS.includes(a.op) && b.t === "set" && (b.name === "R" || b.name === "C")) {
        return { value: true, by: "d\xE9finition d'un intervalle" };
      }
      return null;
  }
  return null;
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
  let relevant = [];
  for (let changed = true; changed; ) {
    changed = false;
    relevant = kb.hyps.map((h) => canonical(h.prop)).filter((h) => [...symbolsOf(h)].some((s) => involved.has(s)));
    for (const h of relevant) {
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
    const decl = relevant.find((h) => h.t === "op" && h.op === "in" && h.args[0].t === "sym" && h.args[0].name === n);
    const pool = decl && decl.t === "op" ? candidatesFor(decl.args[1]) : null;
    if (!pool) return null;
    pools.push(pool);
  }
  let whenTrue = null;
  let whenFalse = null;
  const indices = names.map(() => 0);
  for (let count = 0; count < MAX_COMBINATIONS; count++) {
    const values = new Map(names.map((n, i2) => [n, pools[i2][indices[i2]]]));
    const satisfied = relevant.every((h) => decide(replaceSymbols(h, values))?.value === true);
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
var Contradiction = class extends Error {
  constructor(fact, reason, other) {
    super(`Contradiction : ${show(fact.prop)} \u2014 ${reason}`);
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
function checkConsistency(kb, f) {
  const p = f.prop;
  const d = decide(p);
  if (d && !d.value) throw new Contradiction(f, `c'est faux (${d.by})`, null);
  if (p.t === "op" && p.op === "not") {
    const inner = p.args[0];
    const known = kb.facts.get(key(inner));
    if (known) throw new Contradiction(f, `alors que ${show(inner)} est \xE9tabli`, known.proof);
    const di = decide(inner);
    if (di && di.value) throw new Contradiction(f, `alors que ${show(inner)} est vrai (${di.by})`, null);
  } else {
    const neg = kb.facts.get(key(op("not", p)));
    if (neg) throw new Contradiction(f, `alors que sa n\xE9gation est \xE9tablie`, neg.proof);
  }
}
function assertFact(kb, prop, proof) {
  const queue = [{ prop: canonical(prop), proof }];
  let steps = 0;
  while (queue.length > 0) {
    const f = queue.shift();
    const p = f.prop;
    if (p.t === "op" && p.op === "and") {
      for (const part of p.args) queue.push({ prop: part, proof: f.proof });
      continue;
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
function* solve(kb, goal, s, depth, path) {
  const g = substitute(goal, s);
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
  if (path.has(k)) return;
  const nextPath = new Set(path).add(k);
  for (const th of kb.theorems) {
    const rn = renamer();
    const concl = rn(th.conclusion);
    const u = unify(concl, g, s);
    if (!u) continue;
    for (const [s2, proofs] of solveAll(kb, th.premises.map(rn), u, depth - 1, nextPath)) {
      yield [s2, { prop: substitute(concl, s2), kind: th.admitted ? "admitted" : "thm", label: th.name, children: proofs }];
    }
  }
}
function* solveAll(kb, goals, s, depth, path) {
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
  for (const [s1, p1] of solve(kb, goals[best], s, depth, path)) {
    for (const [s2, others] of solveAll(kb, rest, s1, depth, path)) {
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
  for (const [, proof] of solve(kb, canonical(prop), /* @__PURE__ */ new Map(), BACKWARD_DEPTH, /* @__PURE__ */ new Set())) return proof;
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
      case "not":
        return negate(decideProp(kb, p.args[0]));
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
  }
  const proof = prove(kb, p);
  if (proof) return { value: "True", proof };
  const negProof = prove(kb, op("not", p));
  if (negProof) return { value: "False", proof: negProof };
  const trial = kb.clone();
  try {
    assertFact(trial, p, { prop: p, kind: "absurd", label: "suppos\xE9, pour raisonner par l'absurde", children: [] });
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
    this.line = 0;
  }
  /** Loads a theorem base written in S4M syntax (trusted, not admitted). */
  loadTheorems(source) {
    for (const raw of source.split("\n")) {
      const st = parseStatement(raw);
      if (st.kind === "empty") continue;
      if (st.kind !== "theorem") throw new Error(`Base de th\xE9or\xE8mes : seule \xAB Theorem \xBB est permise (${raw})`);
      this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, false));
    }
  }
  /** Runs one line; returns the text to print. Throws S4MError for user errors. */
  async run(source) {
    const st = parseStatement(source);
    if (st.kind === "empty") return "";
    this.line++;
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
        for (const n of st.names) this.hypothesis(op("in", sym(n), st.set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          this.hypothesis(st.cond);
        }
        return "";
      }
      case "let-sort":
        this.declare(st.name, "generic", st.sort, null);
        return "";
      case "let-def":
        this.checkDeclared(st.value);
        this.declare(st.name, "defined", null, st.value);
        return "";
      case "assume":
        this.checkDeclared(st.prop);
        this.hypothesis(st.prop);
        return "";
      case "theorem":
        this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, true));
        return `Th\xE9or\xE8me ${st.name} admis (non d\xE9montr\xE9).`;
      case "unset":
        return this.unset(st.name);
      case "query": {
        const a = this.decide(st.prop);
        return formatAnswer(a);
      }
      case "why": {
        const a = this.decide(st.prop);
        if (a.proof && key(a.proof.prop) === key(canonical(st.prop))) a.proof = { ...a.proof, prop: st.prop };
        return explain(a);
      }
      case "factor":
        if (st.field !== "Q" && st.field !== "R" && st.field !== "C") throw new S4MError("factor : corps \u211A, \u211D ou \u2102 attendu");
        return factorOver(st.expr, st.field);
      case "empty":
        return "";
    }
  }
  // ---------------------------------------------------------------- helpers
  declare(name, kind, sort, value) {
    const prev = this.kb.symbols.get(name);
    if (prev) throw new S4MError(`${name} est d\xE9j\xE0 d\xE9clar\xE9 (ligne ${prev.line})`);
    this.kb.symbols.set(name, { name, kind, sort, value, line: this.line });
  }
  checkDeclared(t) {
    for (const n of symbolsOf(t)) {
      if (!this.kb.symbols.has(n)) throw new S4MError(`${n} n'est pas d\xE9clar\xE9`);
    }
  }
  expandDefinitions(t) {
    const values = /* @__PURE__ */ new Map();
    for (const s of this.kb.symbols.values()) if (s.kind === "defined" && s.value) values.set(s.name, s.value);
    return values.size ? replaceSymbols(t, values) : t;
  }
  hypothesis(prop) {
    const p = this.expandDefinitions(prop);
    this.kb.hyps.push({ prop: p, line: this.line });
    assertFact(this.kb, p, { prop: p, kind: "hyp", label: `hypoth\xE8se, ligne ${this.line}`, children: [] });
  }
  decide(prop) {
    this.checkDeclared(prop);
    return decideProp(this.kb, this.expandDefinitions(prop));
  }
  unset(name) {
    if (!this.kb.symbols.has(name)) throw new S4MError(`${name} n'est pas d\xE9clar\xE9`);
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
    return `Supprim\xE9 : ${[...removed].join(", ")}`;
  }
  declaredAfter(s, root) {
    return (this.kb.symbols.get(s)?.line ?? 0) >= (this.kb.symbols.get(root)?.line ?? 0);
  }
};
function proofMentions(p, mentions) {
  return mentions(p.prop) || p.children.some((c) => proofMentions(c, mentions));
}
function formatAnswer(a) {
  if (a.value === "Independent" && a.witnesses) {
    const fmt = (m) => [...m].map(([k, v]) => `${k} = ${show(v)}`).join(", ");
    return `Independent \u2014 vrai pour ${fmt(a.witnesses.whenTrue)}, faux pour ${fmt(a.witnesses.whenFalse)}`;
  }
  return a.value;
}
function explain(a) {
  if (a.proof) return `${a.value}
${renderProof(a.proof)}`;
  if (a.refutation) {
    const c = a.refutation;
    return `${a.value}, par l'absurde : en le supposant, on obtient ${show(c.fact.prop)}, ${c.reason}.
${renderProof(c.fact.proof)}`;
  }
  if (a.value === "Independent") return `${formatAnswer(a)}
Les hypoth\xE8ses ne suffisent pas \xE0 trancher.`;
  return `${a.value}
Ni preuve ni r\xE9futation trouv\xE9e avec les th\xE9or\xE8mes disponibles.`;
}
function explainContradiction(c) {
  return `Contradiction : ${show(c.fact.prop)}, ${c.reason}. Rien n'a \xE9t\xE9 ajout\xE9 au contexte.
${renderProof(c.fact.proof)}`;
}
var KIND_LABEL = {
  hyp: (p) => p.label,
  thm: (p) => `th\xE9or\xE8me ${p.label}`,
  admitted: (p) => `th\xE9or\xE8me ${p.label} \u2014 ADMIS`,
  decider: (p) => p.label,
  absurd: (p) => p.label
};
function renderProof(p, prefix = "", last = true, root = true) {
  const head = root ? "" : `${prefix}${last ? "\u2514\u2500 " : "\u251C\u2500 "}`;
  const line = `${head}${show(p.prop)}   [${KIND_LABEL[p.kind](p)}]`;
  const childPrefix = root ? "" : prefix + (last ? "   " : "\u2502  ");
  return [line, ...p.children.map((c, i) => renderProof(c, childPrefix, i === p.children.length - 1, false))].join("\n");
}

// theorems/base.s4m
var base_default = `# Base de th\xE9or\xE8mes du prototype, \xE9crite en syntaxe S4M.
# "(forward)" : r\xE8gle bon march\xE9, appliqu\xE9e d\xE8s qu'un fait arrive.

# ----- Ensembles
Theorem powerset_member (forward): \u2200 E, S, E \u2208 \u{1D4AB}(S) \u21D2 E \u2282 S
Theorem member_subset (forward): \u2200 x, E, S, x \u2208 E \u2227 E \u2282 S \u21D2 x \u2208 S
Theorem subset_trans (forward): \u2200 A, B, C, A \u2282 B \u2227 B \u2282 C \u21D2 A \u2282 C

# ----- Applications
Theorem image_in_codomain (forward): \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u21D2 f(A) \u2282 B
Theorem bounded_image: \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u2227 f(A) is bounded \u21D2 f is bounded

# ----- Topologie de \u211D
Theorem compact_segment: \u2200 a, b, a \u2208 \u211D \u2227 b \u2208 \u211D \u2227 a \u2264 b \u21D2 [a, b] is compact
Theorem continuous_image_compact: \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u2227 f is continuous \u2227 A is compact \u21D2 f(A) is compact
Theorem compact_bounded: \u2200 S, S \u2282 \u211D \u2227 S is compact \u21D2 S is bounded

# ----- Ordre de \u211D
Theorem lt_trans: \u2200 a, b, c, a < b \u2227 b < c \u21D2 a < c
Theorem lt_le_trans: \u2200 a, b, c, a < b \u2227 b \u2264 c \u21D2 a < c
Theorem le_lt_trans: \u2200 a, b, c, a \u2264 b \u2227 b < c \u21D2 a < c
Theorem le_trans: \u2200 a, b, c, a \u2264 b \u2227 b \u2264 c \u21D2 a \u2264 c
Theorem lt_le: \u2200 a, b, a < b \u21D2 a \u2264 b
Theorem lt_not_ge: \u2200 a, b, a < b \u21D2 \xAC(b \u2264 a)
Theorem le_not_gt: \u2200 a, b, a \u2264 b \u21D2 \xAC(b < a)
`;

// src/core/setup.ts
function newEngine() {
  const e = new Engine();
  e.loadTheorems(base_default);
  return e;
}

// src/cli/main.ts
async function runLine(engine, line) {
  try {
    return await engine.run(line);
  } catch (e) {
    if (e instanceof S4MError || e instanceof S4MSyntaxError) return `Erreur : ${e.message}`;
    throw e;
  }
}
async function main() {
  const engine = newEngine();
  const file = process.argv[2];
  if (file) {
    for (const line of (0, import_node_fs2.readFileSync)(file, "utf8").split("\n")) {
      if (!line.trim()) continue;
      const out = await runLine(engine, line);
      console.log(`s4m> ${line}`);
      if (out) console.log(out.replace(/^/gm, "     "));
    }
    return;
  }
  console.log("Solve4Me \u2014 prototype. Ctrl+D pour quitter.");
  const rl = (0, import_node_readline.createInterface)({ input: process.stdin, output: process.stdout, prompt: "s4m> " });
  rl.prompt();
  for await (const line of rl) {
    const out = await runLine(engine, line);
    if (out) console.log(out);
    rl.prompt();
  }
}
void main();
