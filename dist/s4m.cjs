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
function num(p, q3 = 1n) {
  if (q3 === 0n) throw new Error("Division by zero");
  if (q3 < 0n) {
    p = -p;
    q3 = -q3;
  }
  const g = gcd(p, q3) || 1n;
  return { t: "num", p: p / g, q: q3 / g };
}
var op = (o, ...args) => ({ t: "op", op: o, args });
var sym = (name) => ({ t: "sym", name });
function fold(t) {
  if (t.t === "num") {
    const r = num(t.p, t.q);
    return t.decimals === void 0 ? r : { ...r, decimals: t.decimals };
  }
  if (t.t !== "op") return t;
  const args = t.args.map(fold);
  const n2 = args.every((a) => a.t === "num") ? args : null;
  if (n2) {
    switch (t.op) {
      case "add":
        return num(n2[0].p * n2[1].q + n2[1].p * n2[0].q, n2[0].q * n2[1].q);
      case "sub":
        return num(n2[0].p * n2[1].q - n2[1].p * n2[0].q, n2[0].q * n2[1].q);
      case "mul":
        return num(n2[0].p * n2[1].p, n2[0].q * n2[1].q);
      case "div":
        if (n2[1].p === 0n) break;
        return num(n2[0].p * n2[1].q, n2[0].q * n2[1].p);
      case "neg":
        return num(-n2[0].p, n2[0].q);
      case "pow":
        if (n2[1].q === 1n && n2[1].p >= 0n) return num(n2[0].p ** n2[1].p, n2[0].q ** n2[1].p);
    }
  }
  return { t: "op", op: t.op, args };
}
function formatDecimal(t, places) {
  if (t.t !== "num") return show(t);
  const scaled = t.p * 10n ** BigInt(places) / t.q;
  const sign2 = scaled < 0n ? "-" : "";
  const digits = (scaled < 0n ? -scaled : scaled).toString().padStart(places + 1, "0");
  return places === 0 ? sign2 + digits : `${sign2}${digits.slice(0, -places)}.${digits.slice(-places)}`;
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
  subseteq: "\u2286",
  subsetneq: "\u228A",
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
      if (t.decimals !== void 0) {
        const text = formatDecimal({ t: "num", p: t.p, q: t.q }, t.decimals);
        return text.includes(".") ? text.replace(/\.?0+$/, "") : text;
      }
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
          if (inner.t === "op" && inner.op === "subseteq") return `${show(inner.args[0])} \u2288 ${show(inner.args[1])}`;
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
        // A number times ⅈ is written as on paper: 2ⅈ, 0.866ⅈ.
        case "mul":
          return a[0].t === "num" && a[1].t === "op" && a[1].op === "imag" ? `${show(a[0])}\u2148` : `${wrap(a[0], 7)}\xB7${wrap(a[1], 8)}`;
        case "div":
          return `${wrap(a[0], 7)}/${wrap(a[1], 8)}`;
        case "neg":
          return a[0].t === "op" && a[0].op === "inf" ? "-\u221E" : `-${wrap(a[0], 8)}`;
        case "inf":
          return "+\u221E";
        case "imag":
          return "\u2148";
        case "solve":
          return `solve(${show(a[0])}${a[1] ? ` for ${show(a[1])}` : ""})`;
        case "nsolve":
          return `nsolve(${show(a[0])}${a[2] ? ` for ${show(a[2])}` : ""}${a[1] && key(a[1]) !== "10" ? `, ${show(a[1])}` : ""})`;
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
          return isZero(a[0]) && isPlusInf(a[1]) ? "\u211D\u208A*" : `]${show(a[0])}, ${show(a[1])}[`;
        case "ico":
          return isZero(a[0]) && isPlusInf(a[1]) ? "\u211D\u208A" : `[${show(a[0])}, ${show(a[1])}[`;
        case "ioc":
          return `]${show(a[0])}, ${show(a[1])}]`;
        case "finite":
          return a.length ? `{${a.map(show).join(", ")}}` : "\u2205";
        case "union":
          return `${wrap(a[0], 6)} \u222A ${wrap(a[1], 7)}`;
        case "setminus":
          if (a[0].t === "set" && a[1].t === "op" && a[1].op === "finite" && a[1].args.length === 1 && isZero(a[1].args[0])) return `${show(a[0])}*`;
          return `${wrap(a[0], 6)} \u2216 ${wrap(a[1], 7)}`;
        case "inter":
          if (a[0].t === "set" && a[1].t === "op" && (a[1].op === "ico" || a[1].op === "ioo") && isZero(a[1].args[0]) && isPlusInf(a[1].args[1])) {
            return `${show(a[0])}\u208A${a[1].op === "ioo" ? "*" : ""}`;
          }
          return `${wrap(a[0], 7)} \u2229 ${wrap(a[1], 8)}`;
        case "pi":
          return "\u03C0";
        case "euler":
          return "\u2147";
      }
      if (t.op === "fn:sqrt") {
        const r = a[0];
        const atom2 = r.t === "num" && r.q === 1n && r.p >= 0n || r.t === "sym" || r.t === "var" || r.t === "op" && (r.op === "pi" || r.op === "euler");
        return atom2 ? `\u221A${show(r)}` : `\u221A(${show(r)})`;
      }
      if (t.op === "fn:abs") return `|${show(a[0])}|`;
      if (t.op.startsWith("fn:")) {
        const fn = t.op.slice(3);
        const d = a[1];
        const isDefault = d?.t === "num" && d.q === 1n && (fn === "approx" && d.p === 10n || ["round", "floor", "ceil"].includes(fn) && d.p === 0n);
        return `${fn}(${(isDefault ? a.slice(0, 1) : a).map(show).join(", ")})`;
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
function isPolynomial(t) {
  if (t.t === "num" || t.t === "sym") return true;
  if (t.t !== "op") return false;
  switch (t.op) {
    case "add":
    case "sub":
    case "mul":
    case "neg":
      return t.args.every(isPolynomial);
    case "div":
      return isPolynomial(t.args[0]) && t.args[1].t === "num";
    case "pow":
      return isPolynomial(t.args[0]) && t.args[1].t === "num" && t.args[1].q === 1n && t.args[1].p >= 0n;
  }
  return false;
}
function isZero(t) {
  return t.t === "num" && t.p === 0n;
}
function isPlusInf(t) {
  return t.t === "op" && t.op === "inf";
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
  "subseteq",
  "subsetneq",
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
  "inter",
  "solve",
  "nsolve",
  "for",
  "oo"
]);
var op2 = (o, ...args) => ({ t: "op", op: o, args });
var fold2 = (head, tail) => tail.reduce((l, [o, r]) => op2(o, l, r), head);
var ZERO = { t: "num", p: 0n, q: 1n };
var INF = op2("inf");
function signedSet(base, plus, star) {
  if (!plus && !star) return base;
  if (plus && base.name === "C") return null;
  if (!plus) return op2("setminus", base, op2("finite", ZERO));
  if (base.name === "N") return star ? op2("setminus", base, op2("finite", ZERO)) : base;
  const half = star ? op2("ioo", ZERO, INF) : op2("ico", ZERO, INF);
  return base.name === "R" ? half : op2("inter", base, half);
}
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
  var peg$c2 = ":";
  var peg$c3 = "=";
  var peg$c4 = "such";
  var peg$c5 = "that";
  var peg$c6 = "st";
  var peg$c7 = "Assume";
  var peg$c8 = "Theorem";
  var peg$c9 = "(";
  var peg$c10 = "forward";
  var peg$c11 = ")";
  var peg$c12 = '"';
  var peg$c13 = "is";
  var peg$c14 = ",";
  var peg$c15 = "Unset";
  var peg$c16 = "why";
  var peg$c17 = "Why";
  var peg$c18 = "?";
  var peg$c19 = "factor";
  var peg$c20 = "over";
  var peg$c21 = "solve";
  var peg$c22 = "for";
  var peg$c23 = "nsolve";
  var peg$c24 = "\u21D2";
  var peg$c25 = "=>";
  var peg$c26 = "\u2228";
  var peg$c27 = "or";
  var peg$c28 = "\u2227";
  var peg$c29 = "and";
  var peg$c30 = "\xAC";
  var peg$c31 = "not";
  var peg$c32 = "subseteq";
  var peg$c33 = "subset";
  var peg$c34 = "\u228A";
  var peg$c35 = "subsetneq";
  var peg$c36 = "\u2209";
  var peg$c37 = "notin";
  var peg$c38 = "\u2264";
  var peg$c39 = "<=";
  var peg$c40 = "\u2265";
  var peg$c41 = ">=";
  var peg$c42 = "\u2260";
  var peg$c43 = "!=";
  var peg$c44 = "<";
  var peg$c45 = ">";
  var peg$c46 = "\u2208";
  var peg$c47 = "in";
  var peg$c48 = "\u2200";
  var peg$c49 = "forall";
  var peg$c50 = "+";
  var peg$c51 = "\u222A";
  var peg$c52 = "union";
  var peg$c53 = "\u2148";
  var peg$c54 = "\u03C0";
  var peg$c55 = "\u2147";
  var peg$c56 = "/";
  var peg$c57 = "\u2229";
  var peg$c58 = "inter";
  var peg$c59 = "^";
  var peg$c60 = "pi";
  var peg$c61 = "approx";
  var peg$c62 = "\u221E";
  var peg$c63 = "oo";
  var peg$c64 = "\u2205";
  var peg$c65 = "\u221A";
  var peg$c66 = "|";
  var peg$c67 = "\u{1D4AB}";
  var peg$c68 = "Pow";
  var peg$c69 = "\u{1D4D5}_A";
  var peg$c70 = "App";
  var peg$c71 = "\u{1D4D5}";
  var peg$c72 = "Fun";
  var peg$c73 = "{";
  var peg$c74 = "}";
  var peg$c75 = "\u2192";
  var peg$c76 = "->";
  var peg$c77 = "sqrt";
  var peg$c78 = "exp";
  var peg$c79 = "ln";
  var peg$c80 = "sin";
  var peg$c81 = "cos";
  var peg$c82 = "tan";
  var peg$c83 = "abs";
  var peg$c84 = "round";
  var peg$c85 = "floor";
  var peg$c86 = "ceil";
  var peg$c87 = "\u208A";
  var peg$c88 = "*";
  var peg$c89 = "\u2115";
  var peg$c90 = "NN";
  var peg$c91 = "\u2124";
  var peg$c92 = "ZZ";
  var peg$c93 = "\u211A";
  var peg$c94 = "QQ";
  var peg$c95 = "\u211D";
  var peg$c96 = "RR";
  var peg$c97 = "\u2102";
  var peg$c98 = "CC";
  var peg$c99 = ".";
  var peg$r0 = /^[^\n]/;
  var peg$r1 = /^[^"]/;
  var peg$r2 = /^[\u2282\u2286]/;
  var peg$r3 = /^[\u2212\-]/;
  var peg$r4 = /^[\\\u2216]/;
  var peg$r5 = /^[*\xB7]/;
  var peg$r6 = /^[\-\u2212]/;
  var peg$r7 = /^[[\]]/;
  var peg$r8 = /^[0-9([{\u221A\u03C0\u2148\u2147\u221E|]/;
  var peg$r9 = /^[0-9]/;
  var peg$r10 = /^[a-zA-Z]/;
  var peg$r11 = /^[a-zA-Z0-9_']/;
  var peg$r12 = /^[ \t]/;
  var peg$e0 = peg$literalExpectation("#", false);
  var peg$e1 = peg$classExpectation(["\n"], true, false);
  var peg$e2 = peg$literalExpectation("Let", false);
  var peg$e3 = peg$literalExpectation(":", false);
  var peg$e4 = peg$literalExpectation("=", false);
  var peg$e5 = peg$literalExpectation("such", false);
  var peg$e6 = peg$literalExpectation("that", false);
  var peg$e7 = peg$literalExpectation("st", false);
  var peg$e8 = peg$literalExpectation("Assume", false);
  var peg$e9 = peg$literalExpectation("Theorem", false);
  var peg$e10 = peg$literalExpectation("(", false);
  var peg$e11 = peg$literalExpectation("forward", false);
  var peg$e12 = peg$literalExpectation(")", false);
  var peg$e13 = peg$literalExpectation('"', false);
  var peg$e14 = peg$classExpectation(['"'], true, false);
  var peg$e15 = peg$literalExpectation("is", false);
  var peg$e16 = peg$literalExpectation(",", false);
  var peg$e17 = peg$literalExpectation("Unset", false);
  var peg$e18 = peg$literalExpectation("why", false);
  var peg$e19 = peg$literalExpectation("Why", false);
  var peg$e20 = peg$literalExpectation("?", false);
  var peg$e21 = peg$literalExpectation("factor", false);
  var peg$e22 = peg$literalExpectation("over", false);
  var peg$e23 = peg$literalExpectation("solve", false);
  var peg$e24 = peg$literalExpectation("for", false);
  var peg$e25 = peg$literalExpectation("nsolve", false);
  var peg$e26 = peg$literalExpectation("\u21D2", false);
  var peg$e27 = peg$literalExpectation("=>", false);
  var peg$e28 = peg$literalExpectation("\u2228", false);
  var peg$e29 = peg$literalExpectation("or", false);
  var peg$e30 = peg$literalExpectation("\u2227", false);
  var peg$e31 = peg$literalExpectation("and", false);
  var peg$e32 = peg$literalExpectation("\xAC", false);
  var peg$e33 = peg$literalExpectation("not", false);
  var peg$e34 = peg$classExpectation(["\u2282", "\u2286"], false, false);
  var peg$e35 = peg$literalExpectation("subseteq", false);
  var peg$e36 = peg$literalExpectation("subset", false);
  var peg$e37 = peg$literalExpectation("\u228A", false);
  var peg$e38 = peg$literalExpectation("subsetneq", false);
  var peg$e39 = peg$literalExpectation("\u2209", false);
  var peg$e40 = peg$literalExpectation("notin", false);
  var peg$e41 = peg$literalExpectation("\u2264", false);
  var peg$e42 = peg$literalExpectation("<=", false);
  var peg$e43 = peg$literalExpectation("\u2265", false);
  var peg$e44 = peg$literalExpectation(">=", false);
  var peg$e45 = peg$literalExpectation("\u2260", false);
  var peg$e46 = peg$literalExpectation("!=", false);
  var peg$e47 = peg$literalExpectation("<", false);
  var peg$e48 = peg$literalExpectation(">", false);
  var peg$e49 = peg$literalExpectation("\u2208", false);
  var peg$e50 = peg$literalExpectation("in", false);
  var peg$e51 = peg$literalExpectation("\u2200", false);
  var peg$e52 = peg$literalExpectation("forall", false);
  var peg$e53 = peg$literalExpectation("+", false);
  var peg$e54 = peg$classExpectation(["\u2212", "-"], false, false);
  var peg$e55 = peg$literalExpectation("\u222A", false);
  var peg$e56 = peg$literalExpectation("union", false);
  var peg$e57 = peg$classExpectation(["\\", "\u2216"], false, false);
  var peg$e58 = peg$literalExpectation("\u2148", false);
  var peg$e59 = peg$literalExpectation("\u03C0", false);
  var peg$e60 = peg$literalExpectation("\u2147", false);
  var peg$e61 = peg$classExpectation(["*", "\xB7"], false, false);
  var peg$e62 = peg$literalExpectation("/", false);
  var peg$e63 = peg$literalExpectation("\u2229", false);
  var peg$e64 = peg$literalExpectation("inter", false);
  var peg$e65 = peg$classExpectation(["-", "\u2212"], false, false);
  var peg$e66 = peg$literalExpectation("^", false);
  var peg$e67 = peg$literalExpectation("pi", false);
  var peg$e68 = peg$literalExpectation("approx", false);
  var peg$e69 = peg$literalExpectation("\u221E", false);
  var peg$e70 = peg$literalExpectation("oo", false);
  var peg$e71 = peg$literalExpectation("\u2205", false);
  var peg$e72 = peg$literalExpectation("\u221A", false);
  var peg$e73 = peg$literalExpectation("|", false);
  var peg$e74 = peg$literalExpectation("\u{1D4AB}", false);
  var peg$e75 = peg$literalExpectation("Pow", false);
  var peg$e76 = peg$literalExpectation("\u{1D4D5}_A", false);
  var peg$e77 = peg$literalExpectation("App", false);
  var peg$e78 = peg$literalExpectation("\u{1D4D5}", false);
  var peg$e79 = peg$literalExpectation("Fun", false);
  var peg$e80 = peg$literalExpectation("{", false);
  var peg$e81 = peg$literalExpectation("}", false);
  var peg$e82 = peg$literalExpectation("\u2192", false);
  var peg$e83 = peg$literalExpectation("->", false);
  var peg$e84 = peg$literalExpectation("sqrt", false);
  var peg$e85 = peg$literalExpectation("exp", false);
  var peg$e86 = peg$literalExpectation("ln", false);
  var peg$e87 = peg$literalExpectation("sin", false);
  var peg$e88 = peg$literalExpectation("cos", false);
  var peg$e89 = peg$literalExpectation("tan", false);
  var peg$e90 = peg$literalExpectation("abs", false);
  var peg$e91 = peg$literalExpectation("round", false);
  var peg$e92 = peg$literalExpectation("floor", false);
  var peg$e93 = peg$literalExpectation("ceil", false);
  var peg$e94 = peg$classExpectation(["[", "]"], false, false);
  var peg$e95 = peg$literalExpectation("\u208A", false);
  var peg$e96 = peg$literalExpectation("*", false);
  var peg$e97 = peg$classExpectation([["0", "9"], "(", "[", "{", "\u221A", "\u03C0", "\u2148", "\u2147", "\u221E", "|"], false, false);
  var peg$e98 = peg$literalExpectation("\u2115", false);
  var peg$e99 = peg$literalExpectation("NN", false);
  var peg$e100 = peg$literalExpectation("\u2124", false);
  var peg$e101 = peg$literalExpectation("ZZ", false);
  var peg$e102 = peg$literalExpectation("\u211A", false);
  var peg$e103 = peg$literalExpectation("QQ", false);
  var peg$e104 = peg$literalExpectation("\u211D", false);
  var peg$e105 = peg$literalExpectation("RR", false);
  var peg$e106 = peg$literalExpectation("\u2102", false);
  var peg$e107 = peg$literalExpectation("CC", false);
  var peg$e108 = peg$classExpectation([["0", "9"]], false, false);
  var peg$e109 = peg$literalExpectation(".", false);
  var peg$e110 = peg$classExpectation([["a", "z"], ["A", "Z"]], false, false);
  var peg$e111 = peg$classExpectation([["a", "z"], ["A", "Z"], ["0", "9"], "_", "'"], false, false);
  var peg$e112 = peg$classExpectation([" ", "	"], false, false);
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
    return { kind: "let-in", names, rel: "in", set, cond: cond ?? null };
  };
  var peg$f4 = function(names, rel2, set, cond) {
    return { kind: "let-in", names, rel: rel2, set, cond: cond ?? null };
  };
  var peg$f5 = function(prop) {
    return { kind: "assume", prop };
  };
  var peg$f6 = function(name, title, fwd, vars, body) {
    return { kind: "theorem", name, title, forward: fwd !== null, vars, body };
  };
  var peg$f7 = function(text2) {
    return text2.trim();
  };
  var peg$f8 = function(name) {
    return { kind: "unset", name };
  };
  var peg$f9 = function(prop) {
    return { kind: "why", prop };
  };
  var peg$f10 = function(expr, field) {
    return { kind: "factor", expr, field: field.name };
  };
  var peg$f11 = function(prop, unknown) {
    return { kind: "solve", prop, unknown: unknown ?? null };
  };
  var peg$f12 = function(prop, unknown, digits) {
    return { kind: "nsolve", prop, unknown: unknown ?? null, digits: digits ?? null };
  };
  var peg$f13 = function(prop) {
    return { kind: "query", prop };
  };
  var peg$f14 = function(expr) {
    return { kind: "eval", expr };
  };
  var peg$f15 = function(l, r) {
    return r ? op2("implies", l, r) : l;
  };
  var peg$f16 = function(h, r) {
    return ["or", r];
  };
  var peg$f17 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f18 = function(h, r) {
    return ["and", r];
  };
  var peg$f19 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f20 = function(p) {
    return op2("not", p);
  };
  var peg$f21 = function(p) {
    return p;
  };
  var peg$f22 = function(l, o, r) {
    return op2(o, l, r);
  };
  var peg$f23 = function(t, p) {
    return op2("is:" + p, t);
  };
  var peg$f24 = function() {
    return "subseteq";
  };
  var peg$f25 = function() {
    return "subsetneq";
  };
  var peg$f26 = function() {
    return "notin";
  };
  var peg$f27 = function() {
    return "in";
  };
  var peg$f28 = function() {
    return "le";
  };
  var peg$f29 = function() {
    return "ge";
  };
  var peg$f30 = function() {
    return "neq";
  };
  var peg$f31 = function() {
    return "lt";
  };
  var peg$f32 = function() {
    return "gt";
  };
  var peg$f33 = function() {
    return "eq";
  };
  var peg$f34 = function(h, o, r) {
    return [o, r];
  };
  var peg$f35 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f36 = function() {
    return "add";
  };
  var peg$f37 = function() {
    return "sub";
  };
  var peg$f38 = function() {
    return "union";
  };
  var peg$f39 = function() {
    return "setminus";
  };
  var peg$f40 = function(h, o, r) {
    return [o, r];
  };
  var peg$f41 = function(h, t) {
    return fold2(h, t);
  };
  var peg$f42 = function(u, cs) {
    return cs.reduce((t, c) => op2("mul", t, c), u);
  };
  var peg$f43 = function() {
    return op2("imag");
  };
  var peg$f44 = function() {
    return op2("pi");
  };
  var peg$f45 = function() {
    return op2("euler");
  };
  var peg$f46 = function() {
    return "mul";
  };
  var peg$f47 = function() {
    return "div";
  };
  var peg$f48 = function() {
    return "inter";
  };
  var peg$f49 = function(u) {
    return op2("neg", u);
  };
  var peg$f50 = function(u) {
    return u;
  };
  var peg$f51 = function(b, e) {
    return op2("pow", b, e);
  };
  var peg$f52 = function(head, calls) {
    return calls.reduce((f, args) => op2("apply", f, ...args), head);
  };
  var peg$f53 = function() {
    return op2("pi");
  };
  var peg$f54 = function() {
    return op2("euler");
  };
  var peg$f55 = function(name, a) {
    return op2("fn:" + name, a);
  };
  var peg$f56 = function(name, a, places) {
    return op2("fn:" + name, a, places ?? { t: "num", p: 0n, q: 1n });
  };
  var peg$f57 = function(a, digits) {
    return op2("fn:approx", a, digits ?? { t: "num", p: 10n, q: 1n });
  };
  var peg$f58 = function(prop, unknown) {
    return unknown ? op2("solve", prop, { t: "sym", name: unknown }) : op2("solve", prop);
  };
  var peg$f59 = function(prop, unknown, digits) {
    const n2 = digits ?? { t: "num", p: 10n, q: 1n };
    return unknown ? op2("nsolve", prop, n2, { t: "sym", name: unknown }) : op2("nsolve", prop, n2);
  };
  var peg$f60 = function() {
    return op2("inf");
  };
  var peg$f61 = function() {
    return op2("imag");
  };
  var peg$f62 = function() {
    return op2("finite");
  };
  var peg$f63 = function(a) {
    return op2("fn:sqrt", a);
  };
  var peg$f64 = function(a) {
    return op2("fn:abs", a);
  };
  var peg$f65 = function(e) {
    return op2("Pow", e);
  };
  var peg$f66 = function(a, b) {
    return op2("FA", a, b);
  };
  var peg$f67 = function(a, b) {
    return op2("Fun", a, b);
  };
  var peg$f68 = function(items) {
    return op2("finite", ...items ?? []);
  };
  var peg$f69 = function(t) {
    return t;
  };
  var peg$f70 = function(name) {
    return { t: "sym", name };
  };
  var peg$f71 = function(name) {
    return name;
  };
  var peg$f72 = function(name) {
    return name;
  };
  var peg$f73 = function(o, a, b, c) {
    const kind = (o === "[" ? "c" : "o") + (c === "]" ? "c" : "o");
    return op2("i" + kind, a, b);
  };
  var peg$f74 = function(base, plus, star) {
    const set = signedSet(base, plus !== null, star !== null);
    if (!set) error("\u2102 has no order: \u2102\u208A is not defined (\u2102* is \u2102 \u2216 {0})");
    return set;
  };
  var peg$f75 = function() {
    return { t: "set", name: "N" };
  };
  var peg$f76 = function() {
    return { t: "set", name: "Z" };
  };
  var peg$f77 = function() {
    return { t: "set", name: "Q" };
  };
  var peg$f78 = function() {
    return { t: "set", name: "R" };
  };
  var peg$f79 = function() {
    return { t: "set", name: "C" };
  };
  var peg$f80 = function(i, f) {
    return f === null ? { t: "num", p: BigInt(i), q: 1n } : { t: "num", p: BigInt(i + f), q: 10n ** BigInt(f.length) };
  };
  var peg$f81 = function(h, t) {
    return [h, ...t];
  };
  var peg$f82 = function(h, t) {
    return [h, ...t];
  };
  var peg$f83 = function(name) {
    return KEYWORDS.has(name);
  };
  var peg$f84 = function(name) {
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
                s0 = peg$parseSolveStatement();
                if (s0 === peg$FAILED) {
                  s0 = peg$parseNSolveStatement();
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
          if (input.charCodeAt(peg$currPos) === 58) {
            s5 = peg$c2;
            peg$currPos++;
          } else {
            s5 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e3);
            }
          }
          if (s5 !== peg$FAILED) {
            s6 = peg$parse_();
            if (input.charCodeAt(peg$currPos) === 61) {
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
              s9 = peg$parseAdditive();
              if (s9 !== peg$FAILED) {
                peg$savedPos = s0;
                s0 = peg$f1(s3, s9);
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
              s5 = peg$c2;
              peg$currPos++;
            } else {
              s5 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e3);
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
                s5 = peg$parseSubsetOp();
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
                    s0 = peg$f4(s3, s5, s7, s8);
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
          s0 = peg$f5(s3);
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
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14;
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
          s5 = peg$parseTheoremTitle();
          if (s5 === peg$FAILED) {
            s5 = null;
          }
          s6 = peg$parse_();
          s7 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 40) {
            s8 = peg$c9;
            peg$currPos++;
          } else {
            s8 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e10);
            }
          }
          if (s8 !== peg$FAILED) {
            s9 = peg$parse_();
            if (input.substr(peg$currPos, 7) === peg$c10) {
              s10 = peg$c10;
              peg$currPos += 7;
            } else {
              s10 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e11);
              }
            }
            if (s10 !== peg$FAILED) {
              s11 = peg$parse_();
              if (input.charCodeAt(peg$currPos) === 41) {
                s12 = peg$c11;
                peg$currPos++;
              } else {
                s12 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e12);
                }
              }
              if (s12 !== peg$FAILED) {
                s8 = [s8, s9, s10, s11, s12];
                s7 = s8;
              } else {
                peg$currPos = s7;
                s7 = peg$FAILED;
              }
            } else {
              peg$currPos = s7;
              s7 = peg$FAILED;
            }
          } else {
            peg$currPos = s7;
            s7 = peg$FAILED;
          }
          if (s7 === peg$FAILED) {
            s7 = null;
          }
          s8 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 58) {
            s9 = peg$c2;
            peg$currPos++;
          } else {
            s9 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e3);
            }
          }
          if (s9 !== peg$FAILED) {
            s10 = peg$parse_();
            s11 = peg$parseForall();
            if (s11 !== peg$FAILED) {
              s12 = peg$parse_();
              s13 = peg$parseTheoremVars();
              if (s13 !== peg$FAILED) {
                s14 = peg$parseImplies();
                if (s14 !== peg$FAILED) {
                  peg$savedPos = s0;
                  s0 = peg$f6(s3, s5, s7, s13, s14);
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
  function peg$parseTheoremTitle() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 34) {
      s1 = peg$c12;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e13);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$currPos;
      s3 = [];
      s4 = input.charAt(peg$currPos);
      if (peg$r1.test(s4)) {
        peg$currPos++;
      } else {
        s4 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e14);
        }
      }
      if (s4 !== peg$FAILED) {
        while (s4 !== peg$FAILED) {
          s3.push(s4);
          s4 = input.charAt(peg$currPos);
          if (peg$r1.test(s4)) {
            peg$currPos++;
          } else {
            s4 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e14);
            }
          }
        }
      } else {
        s3 = peg$FAILED;
      }
      if (s3 !== peg$FAILED) {
        s2 = input.substring(s2, peg$currPos);
      } else {
        s2 = s3;
      }
      if (s2 !== peg$FAILED) {
        if (input.charCodeAt(peg$currPos) === 34) {
          s3 = peg$c12;
          peg$currPos++;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e13);
          }
        }
        if (s3 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f7(s2);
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
        if (input.substr(peg$currPos, 2) === peg$c13) {
          s7 = peg$c13;
          peg$currPos += 2;
        } else {
          s7 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e15);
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
          s5 = peg$c14;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e16);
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
            if (input.substr(peg$currPos, 2) === peg$c13) {
              s7 = peg$c13;
              peg$currPos += 2;
            } else {
              s7 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e15);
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
              s5 = peg$c14;
              peg$currPos++;
            } else {
              s5 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e16);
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
    if (input.substr(peg$currPos, 5) === peg$c15) {
      s1 = peg$c15;
      peg$currPos += 5;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e17);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseIdent();
        if (s3 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f8(s3);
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
    if (input.substr(peg$currPos, 3) === peg$c16) {
      s1 = peg$c16;
      peg$currPos += 3;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e18);
      }
    }
    if (s1 === peg$FAILED) {
      if (input.substr(peg$currPos, 3) === peg$c17) {
        s1 = peg$c17;
        peg$currPos += 3;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e19);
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
            s5 = peg$c18;
            peg$currPos++;
          } else {
            s5 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e20);
            }
          }
          if (s5 === peg$FAILED) {
            s5 = null;
          }
          peg$savedPos = s0;
          s0 = peg$f9(s3);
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
    if (input.substr(peg$currPos, 6) === peg$c19) {
      s1 = peg$c19;
      peg$currPos += 6;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e21);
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
              if (input.substr(peg$currPos, 4) === peg$c20) {
                s9 = peg$c20;
                peg$currPos += 4;
              } else {
                s9 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e22);
                }
              }
              if (s9 !== peg$FAILED) {
                s10 = peg$parse__();
                if (s10 !== peg$FAILED) {
                  s11 = peg$parseSetConst();
                  if (s11 !== peg$FAILED) {
                    peg$savedPos = s0;
                    s0 = peg$f10(s5, s11);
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
  function peg$parseSolveStatement() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 5) === peg$c21) {
      s1 = peg$c21;
      peg$currPos += 5;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e23);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseImplies();
        if (s3 !== peg$FAILED) {
          s4 = peg$currPos;
          s5 = peg$parse__();
          if (s5 !== peg$FAILED) {
            if (input.substr(peg$currPos, 3) === peg$c22) {
              s6 = peg$c22;
              peg$currPos += 3;
            } else {
              s6 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e24);
              }
            }
            if (s6 !== peg$FAILED) {
              s7 = peg$parse__();
              if (s7 !== peg$FAILED) {
                s8 = peg$parseIdent();
                if (s8 !== peg$FAILED) {
                  s4 = s8;
                } else {
                  peg$currPos = s4;
                  s4 = peg$FAILED;
                }
              } else {
                peg$currPos = s4;
                s4 = peg$FAILED;
              }
            } else {
              peg$currPos = s4;
              s4 = peg$FAILED;
            }
          } else {
            peg$currPos = s4;
            s4 = peg$FAILED;
          }
          if (s4 === peg$FAILED) {
            s4 = null;
          }
          peg$savedPos = s0;
          s0 = peg$f11(s3, s4);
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
  function peg$parseNSolveStatement() {
    var s0, s1, s2, s3, s4, s5, s6, s7, s8, s9;
    s0 = peg$currPos;
    if (input.substr(peg$currPos, 6) === peg$c23) {
      s1 = peg$c23;
      peg$currPos += 6;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e25);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse__();
      if (s2 !== peg$FAILED) {
        s3 = peg$parseImplies();
        if (s3 !== peg$FAILED) {
          s4 = peg$currPos;
          s5 = peg$parse__();
          if (s5 !== peg$FAILED) {
            if (input.substr(peg$currPos, 3) === peg$c22) {
              s6 = peg$c22;
              peg$currPos += 3;
            } else {
              s6 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e24);
              }
            }
            if (s6 !== peg$FAILED) {
              s7 = peg$parse__();
              if (s7 !== peg$FAILED) {
                s8 = peg$parseIdent();
                if (s8 !== peg$FAILED) {
                  s4 = s8;
                } else {
                  peg$currPos = s4;
                  s4 = peg$FAILED;
                }
              } else {
                peg$currPos = s4;
                s4 = peg$FAILED;
              }
            } else {
              peg$currPos = s4;
              s4 = peg$FAILED;
            }
          } else {
            peg$currPos = s4;
            s4 = peg$FAILED;
          }
          if (s4 === peg$FAILED) {
            s4 = null;
          }
          s5 = peg$currPos;
          s6 = peg$parse_();
          if (input.charCodeAt(peg$currPos) === 44) {
            s7 = peg$c14;
            peg$currPos++;
          } else {
            s7 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e16);
            }
          }
          if (s7 !== peg$FAILED) {
            s8 = peg$parse_();
            s9 = peg$parseAdditive();
            if (s9 !== peg$FAILED) {
              s5 = s9;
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
          peg$savedPos = s0;
          s0 = peg$f12(s3, s4, s5);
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
        s3 = peg$c18;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e20);
        }
      }
      if (s3 === peg$FAILED) {
        s3 = null;
      }
      peg$savedPos = s0;
      s0 = peg$f13(s1);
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
      s1 = peg$f14(s1);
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
        s4 = peg$c24;
        peg$currPos++;
      } else {
        s4 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e26);
        }
      }
      if (s4 === peg$FAILED) {
        if (input.substr(peg$currPos, 2) === peg$c25) {
          s4 = peg$c25;
          peg$currPos += 2;
        } else {
          s4 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e27);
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
      s0 = peg$f15(s1, s2);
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
        s5 = peg$c26;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e28);
        }
      }
      if (s5 === peg$FAILED) {
        s5 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c27) {
          s6 = peg$c27;
          peg$currPos += 2;
        } else {
          s6 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e29);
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
          s3 = peg$f16(s1, s7);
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
          s5 = peg$c26;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e28);
          }
        }
        if (s5 === peg$FAILED) {
          s5 = peg$currPos;
          if (input.substr(peg$currPos, 2) === peg$c27) {
            s6 = peg$c27;
            peg$currPos += 2;
          } else {
            s6 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e29);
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
            s3 = peg$f16(s1, s7);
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
      s0 = peg$f17(s1, s2);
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
        s5 = peg$c28;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e30);
        }
      }
      if (s5 === peg$FAILED) {
        s5 = peg$currPos;
        if (input.substr(peg$currPos, 3) === peg$c29) {
          s6 = peg$c29;
          peg$currPos += 3;
        } else {
          s6 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e31);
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
          s3 = peg$f18(s1, s7);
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
          s5 = peg$c28;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e30);
          }
        }
        if (s5 === peg$FAILED) {
          s5 = peg$currPos;
          if (input.substr(peg$currPos, 3) === peg$c29) {
            s6 = peg$c29;
            peg$currPos += 3;
          } else {
            s6 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e31);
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
            s3 = peg$f18(s1, s7);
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
      s0 = peg$f19(s1, s2);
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
      s1 = peg$c30;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e32);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 3) === peg$c31) {
        s2 = peg$c31;
        peg$currPos += 3;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e33);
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
        s0 = peg$f20(s3);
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
          s0 = peg$f21(s3);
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
          s0 = peg$f22(s1, s3, s5);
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
          if (input.substr(peg$currPos, 2) === peg$c13) {
            s3 = peg$c13;
            peg$currPos += 2;
          } else {
            s3 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e15);
            }
          }
          if (s3 !== peg$FAILED) {
            s4 = peg$parse__();
            if (s4 !== peg$FAILED) {
              s5 = peg$parseIdent();
              if (s5 !== peg$FAILED) {
                peg$savedPos = s0;
                s0 = peg$f23(s1, s5);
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
  function peg$parseSubsetOp() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r2.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e34);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 8) === peg$c32) {
        s2 = peg$c32;
        peg$currPos += 8;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e35);
        }
      }
      if (s2 === peg$FAILED) {
        if (input.substr(peg$currPos, 6) === peg$c33) {
          s2 = peg$c33;
          peg$currPos += 6;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e36);
          }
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
      s1 = peg$f24();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 8842) {
        s1 = peg$c34;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e37);
        }
      }
      if (s1 === peg$FAILED) {
        s1 = peg$currPos;
        if (input.substr(peg$currPos, 9) === peg$c35) {
          s2 = peg$c35;
          peg$currPos += 9;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e38);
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
        s1 = peg$f25();
      }
      s0 = s1;
    }
    return s0;
  }
  function peg$parseRelOp() {
    var s0, s1, s2, s3, s4;
    s0 = peg$parseSubsetOp();
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 8713) {
        s1 = peg$c36;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e39);
        }
      }
      if (s1 === peg$FAILED) {
        s1 = peg$currPos;
        if (input.substr(peg$currPos, 5) === peg$c37) {
          s2 = peg$c37;
          peg$currPos += 5;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e40);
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
        s1 = peg$f26();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        s1 = peg$parseIn();
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f27();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 8804) {
            s1 = peg$c38;
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e41);
            }
          }
          if (s1 === peg$FAILED) {
            if (input.substr(peg$currPos, 2) === peg$c39) {
              s1 = peg$c39;
              peg$currPos += 2;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e42);
              }
            }
          }
          if (s1 !== peg$FAILED) {
            peg$savedPos = s0;
            s1 = peg$f28();
          }
          s0 = s1;
          if (s0 === peg$FAILED) {
            s0 = peg$currPos;
            if (input.charCodeAt(peg$currPos) === 8805) {
              s1 = peg$c40;
              peg$currPos++;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e43);
              }
            }
            if (s1 === peg$FAILED) {
              if (input.substr(peg$currPos, 2) === peg$c41) {
                s1 = peg$c41;
                peg$currPos += 2;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e44);
                }
              }
            }
            if (s1 !== peg$FAILED) {
              peg$savedPos = s0;
              s1 = peg$f29();
            }
            s0 = s1;
            if (s0 === peg$FAILED) {
              s0 = peg$currPos;
              if (input.charCodeAt(peg$currPos) === 8800) {
                s1 = peg$c42;
                peg$currPos++;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e45);
                }
              }
              if (s1 === peg$FAILED) {
                if (input.substr(peg$currPos, 2) === peg$c43) {
                  s1 = peg$c43;
                  peg$currPos += 2;
                } else {
                  s1 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e46);
                  }
                }
              }
              if (s1 !== peg$FAILED) {
                peg$savedPos = s0;
                s1 = peg$f30();
              }
              s0 = s1;
              if (s0 === peg$FAILED) {
                s0 = peg$currPos;
                if (input.charCodeAt(peg$currPos) === 60) {
                  s1 = peg$c44;
                  peg$currPos++;
                } else {
                  s1 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e47);
                  }
                }
                if (s1 !== peg$FAILED) {
                  peg$savedPos = s0;
                  s1 = peg$f31();
                }
                s0 = s1;
                if (s0 === peg$FAILED) {
                  s0 = peg$currPos;
                  if (input.charCodeAt(peg$currPos) === 62) {
                    s1 = peg$c45;
                    peg$currPos++;
                  } else {
                    s1 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e48);
                    }
                  }
                  if (s1 !== peg$FAILED) {
                    peg$savedPos = s0;
                    s1 = peg$f32();
                  }
                  s0 = s1;
                  if (s0 === peg$FAILED) {
                    s0 = peg$currPos;
                    if (input.charCodeAt(peg$currPos) === 61) {
                      s1 = peg$c3;
                      peg$currPos++;
                    } else {
                      s1 = peg$FAILED;
                      if (peg$silentFails === 0) {
                        peg$fail(peg$e4);
                      }
                    }
                    if (s1 !== peg$FAILED) {
                      s2 = peg$currPos;
                      peg$silentFails++;
                      if (input.charCodeAt(peg$currPos) === 62) {
                        s3 = peg$c45;
                        peg$currPos++;
                      } else {
                        s3 = peg$FAILED;
                        if (peg$silentFails === 0) {
                          peg$fail(peg$e48);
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
                        s0 = peg$f33();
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
      s0 = peg$c46;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e49);
      }
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.substr(peg$currPos, 2) === peg$c47) {
        s1 = peg$c47;
        peg$currPos += 2;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e50);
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
      s0 = peg$c48;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e51);
      }
    }
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.substr(peg$currPos, 6) === peg$c49) {
        s1 = peg$c49;
        peg$currPos += 6;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e52);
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
          s3 = peg$f34(s1, s5, s7);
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
            s3 = peg$f34(s1, s5, s7);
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
      s0 = peg$f35(s1, s2);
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
      s1 = peg$c50;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e53);
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f36();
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
          peg$fail(peg$e54);
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f37();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8746) {
          s1 = peg$c51;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e55);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 5) === peg$c52) {
            s2 = peg$c52;
            peg$currPos += 5;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e56);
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
          s1 = peg$f38();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          s1 = input.charAt(peg$currPos);
          if (peg$r4.test(s1)) {
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e57);
            }
          }
          if (s1 !== peg$FAILED) {
            peg$savedPos = s0;
            s1 = peg$f39();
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
    s1 = peg$parseFactor();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      s5 = peg$parseMulOp();
      if (s5 !== peg$FAILED) {
        s6 = peg$parse_();
        s7 = peg$parseFactor();
        if (s7 !== peg$FAILED) {
          peg$savedPos = s3;
          s3 = peg$f40(s1, s5, s7);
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
          s7 = peg$parseFactor();
          if (s7 !== peg$FAILED) {
            peg$savedPos = s3;
            s3 = peg$f40(s1, s5, s7);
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
      s0 = peg$f41(s1, s2);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseFactor() {
    var s0, s1, s2, s3, s4, s5;
    s0 = peg$currPos;
    s1 = peg$parseUnary();
    if (s1 !== peg$FAILED) {
      s2 = [];
      s3 = peg$currPos;
      s4 = peg$parse_();
      s5 = peg$parseConstant();
      if (s5 !== peg$FAILED) {
        s3 = s5;
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = peg$currPos;
        s4 = peg$parse_();
        s5 = peg$parseConstant();
        if (s5 !== peg$FAILED) {
          s3 = s5;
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
  function peg$parseConstant() {
    var s0, s1;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 8520) {
      s1 = peg$c53;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e58);
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f43();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 960) {
        s1 = peg$c54;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e59);
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f44();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8519) {
          s1 = peg$c55;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e60);
          }
        }
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f45();
        }
        s0 = s1;
      }
    }
    return s0;
  }
  function peg$parseMulOp() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    s1 = input.charAt(peg$currPos);
    if (peg$r5.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e61);
      }
    }
    if (s1 !== peg$FAILED) {
      peg$savedPos = s0;
      s1 = peg$f46();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 47) {
        s1 = peg$c56;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e62);
        }
      }
      if (s1 !== peg$FAILED) {
        peg$savedPos = s0;
        s1 = peg$f47();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8745) {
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
          if (input.substr(peg$currPos, 5) === peg$c58) {
            s2 = peg$c58;
            peg$currPos += 5;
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
          s1 = peg$f48();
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
    if (peg$r6.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e65);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseUnary();
      if (s3 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f49(s3);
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
      if (input.charCodeAt(peg$currPos) === 43) {
        s1 = peg$c50;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e53);
        }
      }
      if (s1 !== peg$FAILED) {
        s2 = peg$parse_();
        s3 = peg$parseUnary();
        if (s3 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f50(s3);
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
        s3 = peg$c59;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e66);
        }
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        s5 = peg$parseUnary();
        if (s5 !== peg$FAILED) {
          peg$savedPos = s0;
          s0 = peg$f51(s1, s5);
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
      s0 = peg$f52(s1, s2);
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
        s1 = peg$c54;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e59);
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
            peg$fail(peg$e67);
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
        s1 = peg$f53();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8519) {
          s1 = peg$c55;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e60);
          }
        }
        if (s1 !== peg$FAILED) {
          peg$savedPos = s0;
          s1 = peg$f54();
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
                  s0 = peg$f55(s1, s5);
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
                    s8 = peg$c14;
                    peg$currPos++;
                  } else {
                    s8 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e16);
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
                    s0 = peg$f56(s1, s5, s6);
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
              if (input.substr(peg$currPos, 6) === peg$c61) {
                s1 = peg$c61;
                peg$currPos += 6;
              } else {
                s1 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e68);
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
                      s8 = peg$c14;
                      peg$currPos++;
                    } else {
                      s8 = peg$FAILED;
                      if (peg$silentFails === 0) {
                        peg$fail(peg$e16);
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
                      s0 = peg$f57(s5, s6);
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
                if (input.substr(peg$currPos, 5) === peg$c21) {
                  s1 = peg$c21;
                  peg$currPos += 5;
                } else {
                  s1 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e23);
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
                    s5 = peg$parseImplies();
                    if (s5 !== peg$FAILED) {
                      s6 = peg$currPos;
                      s7 = peg$parse__();
                      if (s7 !== peg$FAILED) {
                        if (input.substr(peg$currPos, 3) === peg$c22) {
                          s8 = peg$c22;
                          peg$currPos += 3;
                        } else {
                          s8 = peg$FAILED;
                          if (peg$silentFails === 0) {
                            peg$fail(peg$e24);
                          }
                        }
                        if (s8 !== peg$FAILED) {
                          s9 = peg$parse__();
                          if (s9 !== peg$FAILED) {
                            s10 = peg$parseIdent();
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
                        s0 = peg$f58(s5, s6);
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
                  if (input.substr(peg$currPos, 6) === peg$c23) {
                    s1 = peg$c23;
                    peg$currPos += 6;
                  } else {
                    s1 = peg$FAILED;
                    if (peg$silentFails === 0) {
                      peg$fail(peg$e25);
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
                      s5 = peg$parseImplies();
                      if (s5 !== peg$FAILED) {
                        s6 = peg$currPos;
                        s7 = peg$parse__();
                        if (s7 !== peg$FAILED) {
                          if (input.substr(peg$currPos, 3) === peg$c22) {
                            s8 = peg$c22;
                            peg$currPos += 3;
                          } else {
                            s8 = peg$FAILED;
                            if (peg$silentFails === 0) {
                              peg$fail(peg$e24);
                            }
                          }
                          if (s8 !== peg$FAILED) {
                            s9 = peg$parse__();
                            if (s9 !== peg$FAILED) {
                              s10 = peg$parseIdent();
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
                        s7 = peg$currPos;
                        s8 = peg$parse_();
                        if (input.charCodeAt(peg$currPos) === 44) {
                          s9 = peg$c14;
                          peg$currPos++;
                        } else {
                          s9 = peg$FAILED;
                          if (peg$silentFails === 0) {
                            peg$fail(peg$e16);
                          }
                        }
                        if (s9 !== peg$FAILED) {
                          s10 = peg$parse_();
                          s11 = peg$parseAdditive();
                          if (s11 !== peg$FAILED) {
                            s7 = s11;
                          } else {
                            peg$currPos = s7;
                            s7 = peg$FAILED;
                          }
                        } else {
                          peg$currPos = s7;
                          s7 = peg$FAILED;
                        }
                        if (s7 === peg$FAILED) {
                          s7 = null;
                        }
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
                          peg$savedPos = s0;
                          s0 = peg$f59(s5, s6, s7);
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
                    if (input.charCodeAt(peg$currPos) === 8734) {
                      s1 = peg$c62;
                      peg$currPos++;
                    } else {
                      s1 = peg$FAILED;
                      if (peg$silentFails === 0) {
                        peg$fail(peg$e69);
                      }
                    }
                    if (s1 === peg$FAILED) {
                      s1 = peg$currPos;
                      if (input.substr(peg$currPos, 2) === peg$c63) {
                        s2 = peg$c63;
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
                      s1 = peg$f60();
                    }
                    s0 = s1;
                    if (s0 === peg$FAILED) {
                      s0 = peg$currPos;
                      if (input.charCodeAt(peg$currPos) === 8520) {
                        s1 = peg$c53;
                        peg$currPos++;
                      } else {
                        s1 = peg$FAILED;
                        if (peg$silentFails === 0) {
                          peg$fail(peg$e58);
                        }
                      }
                      if (s1 !== peg$FAILED) {
                        peg$savedPos = s0;
                        s1 = peg$f61();
                      }
                      s0 = s1;
                      if (s0 === peg$FAILED) {
                        s0 = peg$currPos;
                        if (input.charCodeAt(peg$currPos) === 8709) {
                          s1 = peg$c64;
                          peg$currPos++;
                        } else {
                          s1 = peg$FAILED;
                          if (peg$silentFails === 0) {
                            peg$fail(peg$e71);
                          }
                        }
                        if (s1 !== peg$FAILED) {
                          peg$savedPos = s0;
                          s1 = peg$f62();
                        }
                        s0 = s1;
                        if (s0 === peg$FAILED) {
                          s0 = peg$currPos;
                          if (input.charCodeAt(peg$currPos) === 8730) {
                            s1 = peg$c65;
                            peg$currPos++;
                          } else {
                            s1 = peg$FAILED;
                            if (peg$silentFails === 0) {
                              peg$fail(peg$e72);
                            }
                          }
                          if (s1 !== peg$FAILED) {
                            s2 = peg$parse_();
                            s3 = peg$parsePrimary();
                            if (s3 !== peg$FAILED) {
                              peg$savedPos = s0;
                              s0 = peg$f63(s3);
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
                            if (input.charCodeAt(peg$currPos) === 124) {
                              s1 = peg$c66;
                              peg$currPos++;
                            } else {
                              s1 = peg$FAILED;
                              if (peg$silentFails === 0) {
                                peg$fail(peg$e73);
                              }
                            }
                            if (s1 !== peg$FAILED) {
                              s2 = peg$parse_();
                              s3 = peg$parseAdditive();
                              if (s3 !== peg$FAILED) {
                                s4 = peg$parse_();
                                if (input.charCodeAt(peg$currPos) === 124) {
                                  s5 = peg$c66;
                                  peg$currPos++;
                                } else {
                                  s5 = peg$FAILED;
                                  if (peg$silentFails === 0) {
                                    peg$fail(peg$e73);
                                  }
                                }
                                if (s5 !== peg$FAILED) {
                                  peg$savedPos = s0;
                                  s0 = peg$f64(s3);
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
                              s0 = peg$parseInterval();
                              if (s0 === peg$FAILED) {
                                s0 = peg$parseSetConst();
                                if (s0 === peg$FAILED) {
                                  s0 = peg$currPos;
                                  if (input.substr(peg$currPos, 2) === peg$c67) {
                                    s1 = peg$c67;
                                    peg$currPos += 2;
                                  } else {
                                    s1 = peg$FAILED;
                                    if (peg$silentFails === 0) {
                                      peg$fail(peg$e74);
                                    }
                                  }
                                  if (s1 === peg$FAILED) {
                                    s1 = peg$currPos;
                                    if (input.substr(peg$currPos, 3) === peg$c68) {
                                      s2 = peg$c68;
                                      peg$currPos += 3;
                                    } else {
                                      s2 = peg$FAILED;
                                      if (peg$silentFails === 0) {
                                        peg$fail(peg$e75);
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
                                          s0 = peg$f65(s5);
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
                                    if (input.substr(peg$currPos, 4) === peg$c69) {
                                      s1 = peg$c69;
                                      peg$currPos += 4;
                                    } else {
                                      s1 = peg$FAILED;
                                      if (peg$silentFails === 0) {
                                        peg$fail(peg$e76);
                                      }
                                    }
                                    if (s1 === peg$FAILED) {
                                      s1 = peg$currPos;
                                      if (input.substr(peg$currPos, 3) === peg$c70) {
                                        s2 = peg$c70;
                                        peg$currPos += 3;
                                      } else {
                                        s2 = peg$FAILED;
                                        if (peg$silentFails === 0) {
                                          peg$fail(peg$e77);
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
                                                s0 = peg$f66(s5, s9);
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
                                      if (input.substr(peg$currPos, 2) === peg$c71) {
                                        s1 = peg$c71;
                                        peg$currPos += 2;
                                      } else {
                                        s1 = peg$FAILED;
                                        if (peg$silentFails === 0) {
                                          peg$fail(peg$e78);
                                        }
                                      }
                                      if (s1 === peg$FAILED) {
                                        s1 = peg$currPos;
                                        if (input.substr(peg$currPos, 3) === peg$c72) {
                                          s2 = peg$c72;
                                          peg$currPos += 3;
                                        } else {
                                          s2 = peg$FAILED;
                                          if (peg$silentFails === 0) {
                                            peg$fail(peg$e79);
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
                                                  s0 = peg$f67(s5, s9);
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
                                          s1 = peg$c73;
                                          peg$currPos++;
                                        } else {
                                          s1 = peg$FAILED;
                                          if (peg$silentFails === 0) {
                                            peg$fail(peg$e80);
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
                                            s5 = peg$c74;
                                            peg$currPos++;
                                          } else {
                                            s5 = peg$FAILED;
                                            if (peg$silentFails === 0) {
                                              peg$fail(peg$e81);
                                            }
                                          }
                                          if (s5 !== peg$FAILED) {
                                            peg$savedPos = s0;
                                            s0 = peg$f68(s3);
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
                                                s0 = peg$f69(s3);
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
                                              s1 = peg$f70(s1);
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
      s0 = peg$c75;
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e82);
      }
    }
    if (s0 === peg$FAILED) {
      if (input.substr(peg$currPos, 2) === peg$c76) {
        s0 = peg$c76;
        peg$currPos += 2;
      } else {
        s0 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e83);
        }
      }
    }
    return s0;
  }
  function peg$parseBuiltinName() {
    var s0, s1, s2, s3;
    s0 = peg$currPos;
    s1 = peg$currPos;
    if (input.substr(peg$currPos, 4) === peg$c77) {
      s2 = peg$c77;
      peg$currPos += 4;
    } else {
      s2 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e84);
      }
    }
    if (s2 === peg$FAILED) {
      if (input.substr(peg$currPos, 3) === peg$c78) {
        s2 = peg$c78;
        peg$currPos += 3;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e85);
        }
      }
      if (s2 === peg$FAILED) {
        if (input.substr(peg$currPos, 2) === peg$c79) {
          s2 = peg$c79;
          peg$currPos += 2;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e86);
          }
        }
        if (s2 === peg$FAILED) {
          if (input.substr(peg$currPos, 3) === peg$c80) {
            s2 = peg$c80;
            peg$currPos += 3;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e87);
            }
          }
          if (s2 === peg$FAILED) {
            if (input.substr(peg$currPos, 3) === peg$c81) {
              s2 = peg$c81;
              peg$currPos += 3;
            } else {
              s2 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e88);
              }
            }
            if (s2 === peg$FAILED) {
              if (input.substr(peg$currPos, 3) === peg$c82) {
                s2 = peg$c82;
                peg$currPos += 3;
              } else {
                s2 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e89);
                }
              }
              if (s2 === peg$FAILED) {
                if (input.substr(peg$currPos, 3) === peg$c83) {
                  s2 = peg$c83;
                  peg$currPos += 3;
                } else {
                  s2 = peg$FAILED;
                  if (peg$silentFails === 0) {
                    peg$fail(peg$e90);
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
        s0 = peg$f71(s1);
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
    if (input.substr(peg$currPos, 5) === peg$c84) {
      s2 = peg$c84;
      peg$currPos += 5;
    } else {
      s2 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e91);
      }
    }
    if (s2 === peg$FAILED) {
      if (input.substr(peg$currPos, 5) === peg$c85) {
        s2 = peg$c85;
        peg$currPos += 5;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e92);
        }
      }
      if (s2 === peg$FAILED) {
        if (input.substr(peg$currPos, 4) === peg$c86) {
          s2 = peg$c86;
          peg$currPos += 4;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e93);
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
        s0 = peg$f72(s1);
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
    if (peg$r7.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e94);
      }
    }
    if (s1 !== peg$FAILED) {
      s2 = peg$parse_();
      s3 = peg$parseAdditive();
      if (s3 !== peg$FAILED) {
        s4 = peg$parse_();
        if (input.charCodeAt(peg$currPos) === 44) {
          s5 = peg$c14;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e16);
          }
        }
        if (s5 !== peg$FAILED) {
          s6 = peg$parse_();
          s7 = peg$parseAdditive();
          if (s7 !== peg$FAILED) {
            s8 = peg$parse_();
            s9 = input.charAt(peg$currPos);
            if (peg$r7.test(s9)) {
              peg$currPos++;
            } else {
              s9 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e94);
              }
            }
            if (s9 !== peg$FAILED) {
              peg$savedPos = s0;
              s0 = peg$f73(s1, s3, s7, s9);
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
    var s0, s1, s2, s3, s4, s5, s6, s7, s8;
    s0 = peg$currPos;
    s1 = peg$parseSetBase();
    if (s1 !== peg$FAILED) {
      if (input.charCodeAt(peg$currPos) === 8330) {
        s2 = peg$c87;
        peg$currPos++;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e95);
        }
      }
      if (s2 === peg$FAILED) {
        s2 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 43) {
          s3 = peg$c50;
          peg$currPos++;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e53);
          }
        }
        if (s3 !== peg$FAILED) {
          s4 = peg$currPos;
          peg$silentFails++;
          s5 = peg$currPos;
          s6 = peg$parse_();
          s7 = peg$parseOperandStart();
          if (s7 !== peg$FAILED) {
            s6 = [s6, s7];
            s5 = s6;
          } else {
            peg$currPos = s5;
            s5 = peg$FAILED;
          }
          peg$silentFails--;
          if (s5 === peg$FAILED) {
            s4 = void 0;
          } else {
            peg$currPos = s4;
            s4 = peg$FAILED;
          }
          if (s4 !== peg$FAILED) {
            s3 = [s3, s4];
            s2 = s3;
          } else {
            peg$currPos = s2;
            s2 = peg$FAILED;
          }
        } else {
          peg$currPos = s2;
          s2 = peg$FAILED;
        }
      }
      if (s2 === peg$FAILED) {
        s2 = null;
      }
      s3 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 42) {
        s4 = peg$c88;
        peg$currPos++;
      } else {
        s4 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e96);
        }
      }
      if (s4 !== peg$FAILED) {
        s5 = peg$currPos;
        peg$silentFails++;
        s6 = peg$currPos;
        s7 = peg$parse_();
        s8 = peg$parseOperandStart();
        if (s8 !== peg$FAILED) {
          s7 = [s7, s8];
          s6 = s7;
        } else {
          peg$currPos = s6;
          s6 = peg$FAILED;
        }
        peg$silentFails--;
        if (s6 === peg$FAILED) {
          s5 = void 0;
        } else {
          peg$currPos = s5;
          s5 = peg$FAILED;
        }
        if (s5 !== peg$FAILED) {
          s4 = [s4, s5];
          s3 = s4;
        } else {
          peg$currPos = s3;
          s3 = peg$FAILED;
        }
      } else {
        peg$currPos = s3;
        s3 = peg$FAILED;
      }
      if (s3 === peg$FAILED) {
        s3 = null;
      }
      peg$savedPos = s0;
      s0 = peg$f74(s1, s2, s3);
    } else {
      peg$currPos = s0;
      s0 = peg$FAILED;
    }
    return s0;
  }
  function peg$parseOperandStart() {
    var s0;
    s0 = input.charAt(peg$currPos);
    if (peg$r8.test(s0)) {
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e97);
      }
    }
    return s0;
  }
  function peg$parseSetBase() {
    var s0, s1, s2, s3, s4;
    s0 = peg$currPos;
    if (input.charCodeAt(peg$currPos) === 8469) {
      s1 = peg$c89;
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e98);
      }
    }
    if (s1 === peg$FAILED) {
      s1 = peg$currPos;
      if (input.substr(peg$currPos, 2) === peg$c90) {
        s2 = peg$c90;
        peg$currPos += 2;
      } else {
        s2 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e99);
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
      s1 = peg$f75();
    }
    s0 = s1;
    if (s0 === peg$FAILED) {
      s0 = peg$currPos;
      if (input.charCodeAt(peg$currPos) === 8484) {
        s1 = peg$c91;
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e100);
        }
      }
      if (s1 === peg$FAILED) {
        s1 = peg$currPos;
        if (input.substr(peg$currPos, 2) === peg$c92) {
          s2 = peg$c92;
          peg$currPos += 2;
        } else {
          s2 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e101);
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
        s1 = peg$f76();
      }
      s0 = s1;
      if (s0 === peg$FAILED) {
        s0 = peg$currPos;
        if (input.charCodeAt(peg$currPos) === 8474) {
          s1 = peg$c93;
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e102);
          }
        }
        if (s1 === peg$FAILED) {
          s1 = peg$currPos;
          if (input.substr(peg$currPos, 2) === peg$c94) {
            s2 = peg$c94;
            peg$currPos += 2;
          } else {
            s2 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e103);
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
          s1 = peg$f77();
        }
        s0 = s1;
        if (s0 === peg$FAILED) {
          s0 = peg$currPos;
          if (input.charCodeAt(peg$currPos) === 8477) {
            s1 = peg$c95;
            peg$currPos++;
          } else {
            s1 = peg$FAILED;
            if (peg$silentFails === 0) {
              peg$fail(peg$e104);
            }
          }
          if (s1 === peg$FAILED) {
            s1 = peg$currPos;
            if (input.substr(peg$currPos, 2) === peg$c96) {
              s2 = peg$c96;
              peg$currPos += 2;
            } else {
              s2 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e105);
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
            s1 = peg$f78();
          }
          s0 = s1;
          if (s0 === peg$FAILED) {
            s0 = peg$currPos;
            if (input.charCodeAt(peg$currPos) === 8450) {
              s1 = peg$c97;
              peg$currPos++;
            } else {
              s1 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e106);
              }
            }
            if (s1 === peg$FAILED) {
              s1 = peg$currPos;
              if (input.substr(peg$currPos, 2) === peg$c98) {
                s2 = peg$c98;
                peg$currPos += 2;
              } else {
                s2 = peg$FAILED;
                if (peg$silentFails === 0) {
                  peg$fail(peg$e107);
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
              s1 = peg$f79();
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
    if (peg$r9.test(s3)) {
      peg$currPos++;
    } else {
      s3 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e108);
      }
    }
    if (s3 !== peg$FAILED) {
      while (s3 !== peg$FAILED) {
        s2.push(s3);
        s3 = input.charAt(peg$currPos);
        if (peg$r9.test(s3)) {
          peg$currPos++;
        } else {
          s3 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e108);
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
        s3 = peg$c99;
        peg$currPos++;
      } else {
        s3 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e109);
        }
      }
      if (s3 !== peg$FAILED) {
        s4 = peg$currPos;
        s5 = [];
        s6 = input.charAt(peg$currPos);
        if (peg$r9.test(s6)) {
          peg$currPos++;
        } else {
          s6 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e108);
          }
        }
        if (s6 !== peg$FAILED) {
          while (s6 !== peg$FAILED) {
            s5.push(s6);
            s6 = input.charAt(peg$currPos);
            if (peg$r9.test(s6)) {
              peg$currPos++;
            } else {
              s6 = peg$FAILED;
              if (peg$silentFails === 0) {
                peg$fail(peg$e108);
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
      s0 = peg$f80(s1, s2);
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
        s5 = peg$c14;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e16);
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
          s5 = peg$c14;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e16);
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
      s0 = peg$f81(s1, s2);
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
        s5 = peg$c14;
        peg$currPos++;
      } else {
        s5 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e16);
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
          s5 = peg$c14;
          peg$currPos++;
        } else {
          s5 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e16);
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
      s0 = peg$f82(s1, s2);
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
    if (peg$r10.test(s3)) {
      peg$currPos++;
    } else {
      s3 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e110);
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
      s2 = peg$f83(s1);
      if (s2) {
        s2 = peg$FAILED;
      } else {
        s2 = void 0;
      }
      if (s2 !== peg$FAILED) {
        peg$savedPos = s0;
        s0 = peg$f84(s1);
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
    if (peg$r11.test(s0)) {
      peg$currPos++;
    } else {
      s0 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e111);
      }
    }
    return s0;
  }
  function peg$parse_() {
    var s0, s1;
    s0 = [];
    s1 = input.charAt(peg$currPos);
    if (peg$r12.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e112);
      }
    }
    while (s1 !== peg$FAILED) {
      s0.push(s1);
      s1 = input.charAt(peg$currPos);
      if (peg$r12.test(s1)) {
        peg$currPos++;
      } else {
        s1 = peg$FAILED;
        if (peg$silentFails === 0) {
          peg$fail(peg$e112);
        }
      }
    }
    return s0;
  }
  function peg$parse__() {
    var s0, s1;
    s0 = [];
    s1 = input.charAt(peg$currPos);
    if (peg$r12.test(s1)) {
      peg$currPos++;
    } else {
      s1 = peg$FAILED;
      if (peg$silentFails === 0) {
        peg$fail(peg$e112);
      }
    }
    if (s1 !== peg$FAILED) {
      while (s1 !== peg$FAILED) {
        s0.push(s1);
        s1 = input.charAt(peg$currPos);
        if (peg$r12.test(s1)) {
          peg$currPos++;
        } else {
          s1 = peg$FAILED;
          if (peg$silentFails === 0) {
            peg$fail(peg$e112);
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
    case "solve":
      return { ...st, prop: fold(st.prop) };
    case "nsolve":
      return { ...st, prop: fold(st.prop), digits: st.digits ? fold(st.digits) : null };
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
      if (!e.expected) throw new S4MSyntaxError(`${e.message} (column ${col})`);
      throw new S4MSyntaxError(`Unrecognized syntax (column ${col}): "${line.slice(col - 1, col + 20)}"`);
    }
    throw e;
  }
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
        case "euler":
          return "exp(1)";
        case "imag":
          return "i";
      }
      if (t.op.startsWith("fn:")) return `${t.op.slice(3)}(${a[0]})`;
    }
  }
  throw new Error(`Cannot be translated for Giac: ${show(t)}`);
}
function fromGiac(s) {
  return s.replace(/=[-+]?\d+(\.\d+)?(e[-+]?\d+)?([-+]\d+(\.\d+)?(e[-+]?\d+)?\*i)?$/, "").replace(/=[-+]?\d+(\.\d+)?(e[-+]?\d+)?\*i$/, "").replace(/\bi\b/g, "\u2148").replace(/\bexp\(1\)/g, "\u2147").replace(/\be\b(?![+-]?\d)/g, "\u2147").replace(/s4m_/g, "").replace(/abs\(([^()]+)\)/g, "|$1|").replace(/sqrt\(([\w.]+)\)/g, "\u221A$1").replace(/sqrt\(/g, "\u221A(").replace(/\bpi\b/g, "\u03C0").replace(/\*/g, "\xB7");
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
async function complexParts(expr) {
  const ev = await giac();
  const g = toGiac(expr);
  if (fromGiac(ev(`simplify(im(${g}))`)) === "0") return null;
  const re = termFromGiac(ev(`simplify(re(${g}))`));
  const im = termFromGiac(ev(`simplify(im(${g}))`));
  if (!re || !im) throw new Error(`Giac could not separate the real and imaginary parts of ${show(expr)}`);
  return { re, im };
}
function algebraicForm(re, im) {
  const isNum3 = (t) => t.t === "num";
  if (!isNum3(im)) throw new Error("algebraicForm: a number is expected");
  if (im.p === 0n) return re;
  const imag = { t: "op", op: "imag", args: [] };
  const times = (b) => b.p === b.q ? imag : b.p === -b.q ? { t: "op", op: "neg", args: [imag] } : { t: "op", op: "mul", args: [b, imag] };
  if (isNum3(re) && re.p === 0n) return times(im);
  const negative = im.p < 0n;
  return { t: "op", op: negative ? "sub" : "add", args: [re, times(negative ? { ...im, p: -im.p } : im)] };
}
async function approximateNumber(expr, digits) {
  const decimal = async (e) => {
    const { value, places } = await approximateExact(e, digits);
    return value.t === "num" ? { ...value, decimals: places } : value;
  };
  const parts = await complexParts(expr);
  if (!parts) return decimal(expr);
  return algebraicForm(await decimal(parts.re), await decimal(parts.im));
}
async function roundNumber(expr, kind, places) {
  const parts = await complexParts(expr);
  if (!parts) return roundExact(expr, kind, places);
  if (kind !== "round") throw new Error(`${kind} needs a real number (${show(expr)} is not)`);
  const decimal = async (e) => ({ ...await roundExact(e, "round", places), decimals: places });
  return algebraicForm(await decimal(parts.re), await decimal(parts.im));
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
  if (fromGiac(ev(`simplify(im(${g}))`)) !== "0") throw new Error(`${kind} needs a real number (${show(expr)} is not)`);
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
function roundRational(p, q3, kind) {
  const floorDiv3 = (a, b) => a >= 0n ? a / b : -((-a + b - 1n) / b);
  if (kind === "floor") return floorDiv3(p, q3);
  if (kind === "ceil") return -floorDiv3(-p, q3);
  const abs2 = p < 0n ? -p : p;
  const r = (2n * abs2 + q3) / (2n * q3);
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
  if (!vars.length) throw new Error("factor: a polynomial is expected");
  const ev = await giac();
  if (vars.length > 1) {
    if (field !== "Q") throw new Error("factor: over \u211D or \u2102, a polynomial in a single variable is expected");
    const r = ev(`factor(${toGiac(expr)})`);
    if (/error|Error|undef/.test(r)) throw new Error(`Giac: ${r}`);
    return fromGiac(r);
  }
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
  const real2 = roots.filter((r) => ev(`im(${r})`) === "0");
  const complex = roots.filter((r) => ev(`im(${r})`) !== "0");
  const out = real2.map((r) => ev(`${x}-(${r})`));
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
function termFromGiac(s) {
  try {
    const st = parseStatement(fromGiac(s));
    return st.kind === "eval" ? fold(st.expr) : null;
  } catch {
    return null;
  }
}
var INEXACT = /\d\.\d|\d[eE][-+]?\d|rootof|undef|error|Error/;
async function polynomialIn(expr, x) {
  const ev = await giac();
  const g = `expand(${toGiac(expr)})`;
  const expanded = termFromGiac(ev(g));
  const degree = Number(ev(`degree(${g},s4m_${x})`));
  const list = ev(`coeffs(${g},s4m_${x})`);
  if (!expanded || !Number.isInteger(degree) || INEXACT.test(list)) return null;
  const coefficients = splitTopLevel(list.replace(/^(poly1)?\[|\]$/g, "")).map(termFromGiac);
  if (coefficients.some((c) => c === null)) return null;
  return { expanded, degree, coefficients };
}
async function exactRoots(expr, x) {
  const ev = await giac();
  const r = ev(`csolve(expand(${toGiac(expr)})=0,s4m_${x})`);
  if (INEXACT.test(r)) return null;
  const items = splitTopLevel(r.replace(/^(list)?\[|\]$/g, "")).filter((s) => s.trim());
  const roots = items.map((s) => termFromGiac(ev(`simplify(${s})`)));
  return roots.some((t) => t === null) ? null : roots;
}
async function isRealValue(t) {
  const ev = await giac();
  return fromGiac(ev(`simplify(im(${toGiac(t)}))`)) === "0";
}
async function factoredOverQ(expr) {
  const ev = await giac();
  return termFromGiac(ev(`factor(expand(${toGiac(expr)}))`));
}
async function expandPolynomial(expr) {
  const ev = await giac();
  const r = ev(`expand(${toGiac(expr)})`);
  if (/error|Error|undef/.test(r)) return null;
  return termFromGiac(r);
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
var E_DIGITS = 271828182845904523536028747135266249775724709369995n;
var E = { lo: { p: E_DIGITS - 1n, q: PI_DEN }, hi: { p: E_DIGITS + 1n, q: PI_DEN } };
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
  const q3 = a / b;
  return a % b !== 0n && a < 0n !== b < 0n ? q3 - 1n : q3;
}
function down(a) {
  return { p: floorDiv(a.p * SCALE, a.q), q: SCALE };
}
function up(a) {
  return { p: -floorDiv(-a.p * SCALE, a.q), q: SCALE };
}
var tidy = (i) => ({ lo: down(i.lo), hi: up(i.hi) });
function isqrt(n2) {
  if (n2 < 2n) return n2;
  let x = 1n << BigInt(Math.ceil(n2.toString(2).length / 2));
  for (; ; ) {
    const y = x + n2 / x >> 1n;
    if (y >= x) return x;
    x = y;
  }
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
  if (t.op === "euler") return E;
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

// src/core/setcompare.ts
var NUMBER_SETS = {
  N: ["natural"],
  Z: ["natural", "negative integer"],
  Q: ["natural", "negative integer", "non-integer rational"],
  R: ["natural", "negative integer", "non-integer rational", "irrational"],
  C: ["natural", "negative integer", "non-integer rational", "irrational", "non-real complex"]
};
var INTERVALS = ["icc", "ico", "ioc", "ioo"];
var isNum = (t) => t.t === "num";
var isInf = (t) => t.t === "op" && (t.op === "inf" || t.op === "neg" && t.args[0].t === "op" && t.args[0].op === "inf");
var cmp2 = (a, b) => {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
};
var num2 = (p, q3 = 1n) => {
  if (q3 < 0n) [p, q3] = [-p, -q3];
  let [x, y] = [p < 0n ? -p : p, q3];
  while (y) [x, y] = [y, x % y];
  const g = x || 1n;
  return { t: "num", p: p / g, q: q3 / g };
};
function cutsOf(t, out) {
  if (t.t === "set") return t.name in NUMBER_SETS;
  if (t.t !== "op") return false;
  if (t.op === "finite") {
    if (!t.args.every(isNum)) return false;
    out.push(...t.args);
    return true;
  }
  if (INTERVALS.includes(t.op)) {
    for (const b of t.args) {
      if (isNum(b)) out.push(b);
      else if (!isInf(b)) return false;
    }
    return true;
  }
  if (["union", "inter", "setminus"].includes(t.op)) return t.args.every((a) => cutsOf(a, out));
  return false;
}
function contains(t, s, member2) {
  if ("point" in s) return member2(s.point, t);
  if (t.t === "set") return NUMBER_SETS[t.name].includes(s.kind);
  if (t.t !== "op") return null;
  if (t.op === "finite") return false;
  if (INTERVALS.includes(t.op)) {
    if (s.kind === "non-real complex") return false;
    const [a, b] = t.args;
    const afterA = isInf(a) || s.lo !== null && cmp2(s.lo, a) >= 0;
    const beforeB = isInf(b) || s.hi !== null && cmp2(s.hi, b) <= 0;
    return afterA && beforeB;
  }
  const [A, B] = t.args.map((x) => contains(x, s, member2));
  if (A === null || B === null) return null;
  if (t.op === "union") return A || B;
  if (t.op === "inter") return A && B;
  if (t.op === "setminus") return A && !B;
  return null;
}
function floorDiv2(a, b) {
  const q3 = a / b;
  return a % b !== 0n && a < 0n !== b < 0n ? q3 - 1n : q3;
}
function samples(cuts) {
  const sorted2 = [...cuts].sort(cmp2).filter((x, i, all) => i === 0 || cmp2(all[i - 1], x) !== 0);
  const out = [];
  for (let i = 0; i <= sorted2.length; i++) {
    const lo = i === 0 ? null : sorted2[i - 1];
    const hi = i === sorted2.length ? null : sorted2[i];
    const first = lo === null ? null : floorDiv2(lo.p, lo.q) + 1n;
    const last = hi === null ? null : hi.p % hi.q === 0n ? hi.p / hi.q - 1n : floorDiv2(hi.p, hi.q);
    const nat = first === null ? 0n : first < 0n ? 0n : first;
    if (last === null || nat <= last) out.push({ kind: "natural", lo, hi, example: num2(nat) });
    const negTop = last === null ? -1n : last < -1n ? last : -1n;
    if (first === null || negTop >= first) out.push({ kind: "negative integer", lo, hi, example: num2(negTop) });
    const half = (k) => num2(2n * k + 1n, 2n);
    let frac;
    if (lo === null && hi === null) frac = half(0n);
    else if (lo === null) frac = half(floorDiv2(hi.p, hi.q) - 1n);
    else if (hi === null) frac = half(floorDiv2(lo.p, lo.q) + 1n);
    else {
      const mid = num2(lo.p * hi.q + hi.p * lo.q, 2n * lo.q * hi.q);
      const width = num2(hi.p * lo.q - lo.p * hi.q, lo.q * hi.q);
      frac = mid.q !== 1n ? mid : cmp2(width, num2(1n)) > 0 ? half(floorDiv2(mid.p, mid.q)) : num2(lo.p * mid.q + mid.p * lo.q, 2n * lo.q * mid.q);
    }
    out.push({ kind: "non-integer rational", lo, hi, example: frac });
    out.push({ kind: "irrational", lo, hi, example: null });
    if (i < sorted2.length) out.push({ point: sorted2[i] });
  }
  out.push({ kind: "non-real complex", lo: null, hi: null, example: null });
  return out;
}
function describe(s) {
  if ("point" in s) return show(s.point);
  if (s.example) return show(s.example);
  if (s.kind === "non-real complex") return "a non-real complex number (\u2148)";
  const part = `]${s.lo ? show(s.lo) : "-\u221E"}, ${s.hi ? show(s.hi) : "+\u221E"}[`;
  return `an irrational number of ${part}`;
}
function compareSets(a, b, mode, member2) {
  const cuts = [];
  if (!cutsOf(a, cuts) || !cutsOf(b, cuts)) return null;
  for (const s of samples(cuts)) {
    const inA = contains(a, s, member2);
    const inB = contains(b, s, member2);
    if (inA === null || inB === null) return null;
    if (inA === inB || mode === "subseteq" && !inA) continue;
    const [yes, no] = inA ? [a, b] : [b, a];
    if ("point" in s || s.example) {
      const x = describe(s);
      return { value: false, by: `Computation on sets: ${x} \u2208 ${show(yes)} but ${x} \u2209 ${show(no)}` };
    }
    const whole = s.lo === null && s.hi === null;
    const part = whole ? "" : ` of ]${s.lo ? show(s.lo) : "-\u221E"}, ${s.hi ? show(s.hi) : "+\u221E"}[`;
    const kind = s.kind === "irrational" ? `irrational numbers${part}` : "non-real complex numbers (\u2148)";
    return { value: false, by: `Computation on sets: ${show(yes)} contains ${kind}, ${show(no)} does not` };
  }
  const rule = mode === "eq" ? "Computation on sets: the same elements in each part of \u211D cut at the bounds, for each kind of number" : "Computation on sets: every element of the first set is in the second, in each part of \u211D cut at the bounds, for each kind of number";
  return { value: true, by: rule };
}

// src/core/deciders.ts
var BOUNDS = "Interval arithmetic";
var isNum2 = (t) => t.t === "num";
function cmp3(a, b) {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
}
var ORDER = ["N", "Z", "Q", "R", "C"];
var NUMBER_SETS2 = "Inclusion of number sets: \u2115 \u228A \u2124 \u228A \u211A \u228A \u211D \u228A \u2102";
var STRICT = "Definition of a strict inclusion: A \u228A B \u21D4 A \u2286 B \u2227 A \u2260 B";
var detail = (by) => by.replace(/^[^:]*: /, "");
function numIn(n2, s) {
  switch (s) {
    case "N":
      return n2.q === 1n && n2.p >= 0n;
    case "Z":
      return n2.q === 1n;
    default:
      return true;
  }
}
var INTERVAL_OPS = ["icc", "ioo", "ico", "ioc"];
function isInfinite(t) {
  return t.t === "op" && (t.op === "inf" || t.op === "neg" && t.args[0].t === "op" && t.args[0].op === "inf");
}
var op3 = (o, ...args) => ({ t: "op", op: o, args });
var LIMIT = 1e4;
function finiteOf(xs) {
  const sorted2 = [...xs].sort(cmp3).filter((x, i, all) => i === 0 || cmp3(all[i - 1], x) !== 0);
  return op3("finite", ...sorted2);
}
function numbersOf(t) {
  return t.t === "op" && t.op === "finite" && t.args.every(isNum2) ? t.args : null;
}
function filterIn(xs, S, keep) {
  const out = [];
  for (const x of xs) {
    const d = decide(op3("in", x, S));
    if (!d) return null;
    if (d.value === keep) out.push(x);
  }
  return out;
}
function finiteSet(t) {
  if (t.t !== "op") return null;
  const own = numbersOf(t);
  if (own) return finiteOf(own);
  if (INTERVAL_OPS.includes(t.op) && t.op === "icc" && isNum2(t.args[0]) && isNum2(t.args[1]) && cmp3(t.args[0], t.args[1]) === 0) {
    return finiteOf([t.args[0]]);
  }
  const [A, B] = t.args;
  if (t.op === "union") {
    const fa = finiteSet(A);
    const fb = fa && finiteSet(B);
    return fa && fb ? finiteOf([...numbersOf(fa), ...numbersOf(fb)]) : null;
  }
  if (t.op === "setminus") {
    const fa = finiteSet(A);
    const kept = fa && filterIn(numbersOf(fa), B, false);
    return kept ? finiteOf(kept) : null;
  }
  if (t.op === "inter") {
    for (const [X, Y] of [[A, B], [B, A]]) {
      const fx = finiteSet(X);
      const kept = fx && filterIn(numbersOf(fx), Y, true);
      if (kept) return finiteOf(kept);
    }
    for (const [X, Y] of [[A, B], [B, A]]) {
      if (X.t !== "set" || X.name !== "Z" && X.name !== "N") continue;
      if (Y.t !== "op" || !INTERVAL_OPS.includes(Y.op)) continue;
      const [lo, hi] = Y.args;
      if (!isNum2(hi) || !(isNum2(lo) || X.name === "N" && isInfinite(lo))) continue;
      const from = isNum2(lo) ? lo.p / lo.q - 1n : -1n;
      const to = hi.p / hi.q + 1n;
      if (to - from > BigInt(LIMIT)) return null;
      const ints = [];
      for (let k = from; k <= to; k++) ints.push({ t: "num", p: k, q: 1n });
      const kept = filterIn(ints, op3("inter", X, Y), true);
      return kept ? finiteOf(kept) : null;
    }
  }
  return null;
}
function infinite(t) {
  if (t.t === "set") return true;
  if (t.t === "op" && INTERVAL_OPS.includes(t.op)) {
    const [lo, hi] = t.args;
    if (isInfinite(lo) || isInfinite(hi)) return true;
    return isNum2(lo) && isNum2(hi) && cmp3(lo, hi) < 0;
  }
  return false;
}
function equalSets(a, b) {
  const fa = finiteSet(a);
  const fb = finiteSet(b);
  const shown = (t, f) => f && key(f) !== key(t) ? `${show(t)} = ${show(f)}` : null;
  if (fa && fb) {
    const steps = [shown(a, fa), shown(b, fb)].filter(Boolean).join(", ");
    return { value: key(fa) === key(fb), by: `Computation on sets${steps ? `: ${steps}` : ""}` };
  }
  if (fa && infinite(b) || fb && infinite(a)) {
    const [f, inf] = fa ? [a, b] : [b, a];
    return { value: false, by: `Computation on sets: ${show(f)} is finite, ${show(inf)} is not` };
  }
  return isSetTerm(a) && isSetTerm(b) ? compareSets(a, b, "eq", memberOf) : null;
}
function memberOf(x, set) {
  const d = decide(op3("in", x, set));
  return d ? d.value : null;
}
function isSetTerm(t) {
  if (t.t === "set") return true;
  return t.t === "op" && [...INTERVAL_OPS, "finite", "union", "inter", "setminus"].includes(t.op);
}
function decide(p) {
  if (p.t !== "op") return null;
  const [a, b] = p.args;
  switch (p.op) {
    case "not": {
      const d = decide(a);
      return d && { value: !d.value, by: d.by };
    }
    case "lt": {
      if (isNum2(a) && isNum2(b)) return { value: cmp3(a, b) < 0, by: "Exact computation" };
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c < 0, by: BOUNDS };
    }
    case "le": {
      if (isNum2(a) && isNum2(b)) return { value: cmp3(a, b) <= 0, by: "Exact computation" };
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c <= 0, by: BOUNDS };
    }
    case "eq": {
      if (isNum2(a) && isNum2(b)) return { value: cmp3(a, b) === 0, by: "Exact computation" };
      if (key(a) === key(b)) return { value: true, by: "Identity" };
      const sets = equalSets(a, b);
      if (sets) return sets;
      const c = compareByBounds(a, b);
      return c === -1 || c === 1 ? { value: false, by: BOUNDS } : null;
    }
    case "in":
      if (b.t === "op" && (b.op === "setminus" || b.op === "union" || b.op === "inter")) {
        const l = decide({ t: "op", op: "in", args: [a, b.args[0]] });
        const r = decide({ t: "op", op: "in", args: [a, b.args[1]] });
        const by = l?.by ?? r?.by ?? "Exact computation";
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
      if (isNum2(a) && b.t === "set") {
        const value = numIn(a, b.name);
        const why = value ? "Exact computation" : a.q !== 1n ? `${show(a)} is not an integer` : `${show(a)} is negative`;
        return { value, by: why };
      }
      if (isNum2(a) && b.t === "op" && INTERVAL_OPS.includes(b.op) && b.args.every((e) => isNum2(e) || isInfinite(e))) {
        const lo = isInfinite(b.args[0]) ? 1 : cmp3(a, b.args[0]);
        const hi = isInfinite(b.args[1]) ? -1 : cmp3(a, b.args[1]);
        const okLo = b.op === "icc" || b.op === "ico" ? lo >= 0 : lo > 0;
        const okHi = b.op === "icc" || b.op === "ioc" ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: "Exact computation" };
      }
      if (b.t === "op" && b.op === "finite" && b.args.every(isNum2) && isNum2(a)) {
        return { value: b.args.some((e) => cmp3(a, e) === 0), by: "Exact computation" };
      }
      if (!isNum2(a) && b.t === "set" && (b.name === "R" || b.name === "C") && enclose(a)) {
        return { value: true, by: BOUNDS };
      }
      if (!isNum2(a) && b.t === "op" && INTERVAL_OPS.includes(b.op)) {
        const lo = compareByBounds(a, b.args[0]);
        const hi = compareByBounds(a, b.args[1]);
        if (lo === null || hi === null) return null;
        const okLo = b.op === "icc" || b.op === "ico" ? lo >= 0 : lo > 0;
        const okHi = b.op === "icc" || b.op === "ioc" ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: BOUNDS };
      }
      return null;
    case "subsetneq": {
      if (a.t === "set" && b.t === "set") {
        return { value: ORDER.indexOf(a.name) < ORDER.indexOf(b.name), by: NUMBER_SETS2 };
      }
      const broad = decide(op3("subseteq", a, b));
      if (broad && !broad.value) return broad;
      const same = decide(op3("eq", a, b));
      if (same && same.value) return { value: false, by: `${STRICT}; here ${show(a)} = ${show(b)} (${detail(same.by)})` };
      if (broad && same) return { value: true, by: `${STRICT}; here ${detail(broad.by)}, and ${detail(same.by)}` };
      return null;
    }
    case "subseteq":
      if (a.t === "set" && b.t === "set") {
        return { value: ORDER.indexOf(a.name) <= ORDER.indexOf(b.name), by: NUMBER_SETS2 };
      }
      if (a.t === "op" && INTERVAL_OPS.includes(a.op) && b.t === "set" && (b.name === "R" || b.name === "C")) {
        return { value: true, by: "Definition of an interval" };
      }
      return isSetTerm(a) && isSetTerm(b) ? compareSets(a, b, "subseteq", memberOf) : null;
  }
  return null;
}

// src/core/closure.ts
var RANK = { N: 0, Z: 1, Q: 2, R: 3, C: 4 };
var NAMES = ["N", "Z", "Q", "R", "C"];
var Q = RANK.Q;
var R = RANK.R;
var INTERVALS2 = /* @__PURE__ */ new Set(["icc", "ioo", "ico", "ioc"]);
function condition(kb, p) {
  const d = decide(p);
  if (d) return d.value ? { prop: p, kind: "decider", label: d.by, children: [] } : null;
  const lin = decideLinear(kb, p);
  return lin && lin.value ? linearProof(p, lin) : null;
}
var FN_NAME = { "fn:exp": "Exponential", "fn:sin": "Sine", "fn:cos": "Cosine" };
var SYMBOL = { N: "\u2115", Z: "\u2124", Q: "\u211A", R: "\u211D", C: "\u2102" };
var inSet = (t, rank) => op("in", t, { t: "set", name: NAMES[rank] });
var step = (t, rank, label, children) => ({ prop: inSet(t, rank), kind: "decider", label, children });
function member(kb, t, rank) {
  const S = SYMBOL[NAMES[rank]];
  for (const name of NAMES) {
    if (RANK[name] > rank) break;
    const f = kb.facts.get(key(op("in", t, { t: "set", name })));
    if (f) return RANK[name] === rank ? f.proof : step(t, rank, `Inclusion of number sets: ${SYMBOL[name]} \u2286 ${S}`, [f.proof]);
  }
  if (rank >= R) {
    for (const f of kb.facts.values()) {
      const p = f.prop;
      if (p.t === "op" && p.op === "in" && p.args[1].t === "op" && INTERVALS2.has(p.args[1].op) && key(p.args[0]) === key(t)) {
        return step(t, rank, `Intervals: x \u2208 [a, b] \u21D2 x \u2208 ${S}`, [f.proof]);
      }
    }
  }
  if (rank === RANK.N && t.t !== "num") {
    const z = member(kb, t, RANK.Z);
    const nonneg = z && condition(kb, op("le", { t: "num", p: 0n, q: 1n }, t));
    if (z && nonneg) return step(t, rank, "Natural numbers: n \u2208 \u2124 \u2227 n \u2265 0 \u21D2 n \u2208 \u2115", [z, nonneg]);
  }
  if (t.t === "num") {
    const ok = t.q !== 1n ? rank >= Q : t.p >= 0n || rank >= RANK.Z;
    return ok ? step(t, rank, "Exact computation", []) : null;
  }
  if (t.t !== "op") return null;
  const all = (args, r) => {
    const out = [];
    for (const a2 of args) {
      const m = member(kb, a2, r);
      if (!m) return null;
      out.push(m);
    }
    return out;
  };
  const rule = (label, proofs, ...conditions) => {
    if (!proofs) return null;
    const more = [];
    for (const c of conditions) {
      const pc = condition(kb, c);
      if (!pc) return null;
      more.push(pc);
    }
    return step(t, rank, label, [...proofs, ...more]);
  };
  const ZERO6 = { t: "num", p: 0n, q: 1n };
  const [a, b] = t.args;
  switch (t.op) {
    case "pi":
      return rank >= R ? step(t, rank, `Pi: \u03C0 \u2208 ${S}`, []) : null;
    case "euler":
      return rank >= R ? step(t, rank, `Euler's number: \u2147 \u2208 ${S}`, []) : null;
    case "imag":
      return rank >= RANK.C ? step(t, rank, "Imaginary unit: \u2148 \u2208 \u2102", []) : null;
    case "add":
      return rule(`Closure of ${S} under addition: a, b \u2208 ${S} \u21D2 a + b \u2208 ${S}`, all(t.args, rank));
    case "mul":
      return rule(`Closure of ${S} under multiplication: a, b \u2208 ${S} \u21D2 a\xB7b \u2208 ${S}`, all(t.args, rank));
    case "sub":
      return rank >= RANK.Z ? rule(`Closure of ${S} under subtraction: a, b \u2208 ${S} \u21D2 a - b \u2208 ${S}`, all(t.args, rank)) : null;
    case "neg":
      return rank >= RANK.Z ? rule(`Closure of ${S} under the opposite: a \u2208 ${S} \u21D2 -a \u2208 ${S}`, all(t.args, rank)) : null;
    case "div":
      return rank >= Q ? rule(`Closure of ${S} under division: a, b \u2208 ${S} \u2227 b \u2260 0 \u21D2 a/b \u2208 ${S}`, all(t.args, rank), op("not", op("eq", b, ZERO6))) : null;
    case "pow":
      return b.t === "num" && b.q === 1n && b.p >= 0n ? rule(`Closure of ${S} under natural powers: a \u2208 ${S} \u2227 n \u2208 \u2115 \u21D2 a\u207F \u2208 ${S}`, all([a], rank)) : null;
    case "fn:sqrt":
      return rank >= R ? rule("Square root of a real: a \u2208 \u211D \u2227 a \u2265 0 \u21D2 \u221Aa \u2208 \u211D", all([a], R), op("le", ZERO6, a)) : null;
    case "fn:ln":
      return rank >= R ? rule("Logarithm of a real: a \u2208 \u211D \u2227 a > 0 \u21D2 ln(a) \u2208 \u211D", all([a], R), op("lt", ZERO6, a)) : null;
    case "fn:exp":
    case "fn:sin":
    case "fn:cos":
      return rank >= R ? rule(`${FN_NAME[t.op]} of a real: a \u2208 \u211D \u21D2 ${t.op.slice(3)}(a) \u2208 \u211D`, all([a], R)) : null;
    case "fn:abs":
      return rank >= R ? rule("Absolute value: a \u2208 \u2102 \u21D2 |a| \u2208 \u211D", all([a], RANK.C)) : null;
    case "fn:round":
    case "fn:floor":
    case "fn:ceil":
      if (b.t !== "num") return null;
      if (b.p === 0n) return rank >= RANK.Z ? rule(`Rounding: x \u2208 \u211D \u21D2 ${t.op.slice(3)}(x) \u2208 \u2124`, all([a], R)) : null;
      return rank >= Q ? rule(`Rounding: x \u2208 \u211D \u21D2 ${t.op.slice(3)}(x, n) \u2208 \u211A`, all([a], R)) : null;
  }
  return null;
}
function proveMembership(kb, p) {
  if (p.t !== "op" || p.op !== "in") return null;
  const [t, set] = p.args;
  if (set.t !== "set" || !(set.name in RANK)) return null;
  if (kb.facts.has(key(p))) return null;
  return member(kb, t, RANK[set.name]);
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
var ZERO2 = q(0n);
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
    const s = add2(c.get(x) ?? ZERO2, mul2(b, cx));
    if (s.p === 0n) c.delete(x);
    else c.set(x, s);
  }
  return { c, k: add2(mul2(a, u.k), mul2(b, v.k)) };
}
var scale = (u, a) => combine(u, a, constant(ZERO2), ZERO2);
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
  "subseteq",
  "subsetneq"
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
  return { c: /* @__PURE__ */ new Map([[k, ONE]]), k: ZERO2 };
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
  const make = (a2, b2, rel2) => {
    const f = diff(a2, b2);
    return f ? { f, rel: rel2 } : null;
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
function negation(f, rel2) {
  switch (rel2) {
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
  const withConstant = (n2) => ({ c: f.c, k: q(n2) });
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
var LIMIT2 = 3e3;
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
        const n2 = count.get(x) ?? [0, 0];
        n2[cx.p > 0n ? 0 : 1]++;
        count.set(x, n2);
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
      const n2 = scale(c.f, inv(abs(first)));
      const k = [...n2.c].map(([x, v]) => `${x}:${qKey(v)}`).join(",") + `|${qKey(n2.k)}`;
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
        const rel2 = a.rel === "lt" || b.rel === "lt" ? "lt" : "le";
        const found = keep({ f, rel: rel2, from: union(a.from, b.from), rounded: a.rounded || b.rounded });
        if (found) return found;
      }
    }
    if (next.size > LIMIT2) return null;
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
var BY = "Linear arithmetic";
var BY_INTEGERS = "Linear arithmetic, with integer rounding";
function normalKey(f, rel2) {
  const [, first] = f.c.entries().next().value;
  const n2 = scale(f, inv(rel2 === "eq" || rel2 === "ne" ? first : abs(first)));
  return [...n2.c].map(([x, v]) => `${x}:${qKey(v)}`).sort().join(",") + `|${qKey(n2.k)}|${rel2}`;
}
function describe2(goal, facts) {
  const cs = facts.map(constraintOfFact);
  if (!goal.f.c.size || cs.some((c) => !c || !c.f.c.size)) return BY;
  const known = cs;
  if (known.length === 1 && normalKey(known[0].f, known[0].rel) === normalKey(goal.f, goal.rel)) {
    return `${BY}: the same relation, rearranged`;
  }
  if (known.length === 1) return `${BY}: a consequence of it`;
  if (goal.rel === "lt" && known.length === 2) {
    const target = normalKey(goal.f, "le");
    const rels = known.map((c) => normalKey(c.f, c.rel === "ne" ? "le" : c.rel) === target || normalKey(scale(c.f, q(-1n)), "le") === target ? c.rel : "").sort().join(",");
    if (rels === "le,ne") return `${BY}: \u2264 and \u2260 give <`;
  }
  if (goal.rel !== "lt" && goal.rel !== "le" || known.some((c) => c.rel === "ne")) return BY;
  let sum = constant(q(0n));
  for (const c of known) sum = combine(sum, ONE, c.f, ONE);
  if (sum.c.size !== goal.f.c.size) return BY;
  const [x, gx] = goal.f.c.entries().next().value;
  const sx = sum.c.get(x);
  if (!sx) return BY;
  const lambda = mul2(gx, inv(sx));
  for (const [y, gy] of goal.f.c) {
    const sy = sum.c.get(y);
    if (!sy || qKey(mul2(lambda, sy)) !== qKey(gy)) return BY;
  }
  const onlyEqualities = known.every((c) => c.rel === "eq");
  if (!onlyEqualities && lambda.p < 0n) return BY;
  const delta = add2(goal.f.k, neg2(mul2(lambda, sum.k)));
  const strict = !onlyEqualities && known.some((c) => c.rel === "lt");
  const ok = onlyEqualities ? goal.rel === "lt" ? delta.p < 0n : delta.p <= 0n : goal.rel === "lt" && !strict ? delta.p < 0n : delta.p <= 0n;
  if (!ok) return BY;
  if (known.length === 1) return `${BY}: a consequence of it`;
  const factor = abs(lambda);
  const scaled = factor.p === 1n && factor.q === 1n ? "" : factor.p === 1n ? `, divided by ${factor.q}` : `, multiplied by ${factor.p}${factor.q === 1n ? "" : `/${factor.q}`}`;
  return `${BY}: the sum of the premises${scaled}`;
}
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
function implies(facts, f, rel2, ints) {
  const none = /* @__PURE__ */ new Set();
  if (rel2 === "eq") {
    const a = contradictionWithNe([...facts, { f, rel: "lt", from: none }], ints);
    const b = a && contradictionWithNe([...facts, { f: scale(f, neg2(ONE)), rel: "lt", from: none }], ints);
    return a && b ? merge(a, b) : null;
  }
  const n2 = negation(f, rel2);
  return contradictionWithNe([...facts, { ...n2, from: none }], ints);
}
function opaqueTerms(p) {
  const goal = constraintOf(p);
  if (!goal) return [];
  return [...goal.f.c.keys()].map((k) => atomTerms.get(k)).filter((t) => t && t.t === "op");
}
var cache = /* @__PURE__ */ new WeakMap();
function decideLinear(kb, p, except, realsOnly = false) {
  const goal = constraintOf(p);
  if (!goal) return null;
  if (!goal.f.c.size) {
    const holds = !falseConstant(goal);
    return hasObject(p) ? { value: holds, by: BY, facts: [] } : null;
  }
  let perState = cache.get(kb.facts);
  if (!perState) cache.set(kb.facts, perState = /* @__PURE__ */ new Map());
  const id = `${kb.facts.size}|${key(p)}|${except ? key(except.prop) : ""}|${realsOnly}`;
  if (perState.has(id)) return perState.get(id);
  const known = kb.facts.get(key(p));
  if (known && known !== except) {
    const r = { value: true, by: BY, facts: [known] };
    perState.set(id, r);
    return r;
  }
  const facts = relevant(kb, goal.f, except);
  const ints = integers(kb, [goal, ...facts], except);
  let result = null;
  if (facts.length || ints.size) {
    const order = [...kb.facts.values()];
    const sorted2 = (s) => [...s].sort((a, b) => order.indexOf(a) - order.indexOf(b));
    const decided = (value, c, g) => ({ value, by: c.rounded ? BY_INTEGERS : describe2(g, sorted2(c.from)), facts: sorted2(c.from) });
    const attempt = (g) => implies(facts, g.f, g.rel, /* @__PURE__ */ new Map()) ?? (ints.size && !realsOnly ? implies(facts, g.f, g.rel, ints) : null);
    const yes = attempt(goal);
    if (yes) result = decided(true, yes, goal);
    else {
      const n2 = negation(goal.f, goal.rel);
      const no = attempt(n2);
      if (no) result = decided(false, no, n2);
    }
  }
  if (result) {
    const r = result;
    const proved = r.value ? p : negationTerm(p);
    if (proved) r.explain = () => explainInSteps(kb, proved, r, except);
  }
  perState.set(id, result);
  return result;
}
function negationTerm(p) {
  if (p.t !== "op") return null;
  const [a, b] = p.args;
  switch (p.op) {
    case "lt":
      return op("le", b, a);
    case "le":
      return op("lt", b, a);
    case "gt":
      return op("le", a, b);
    case "ge":
      return op("lt", a, b);
    case "eq":
      return op("not", op("eq", a, b));
    case "not":
      return a.t === "op" && a.op === "eq" ? a : null;
  }
  return null;
}
function explainInSteps(kb, p, d, except) {
  if (p.t !== "op") return null;
  if (d.by !== BY_INTEGERS) {
    const chain = transitivity(p, d.facts);
    if (chain) return chain;
  }
  const generic = d.by === BY || d.by === BY_INTEGERS;
  if (p.op === "eq" && generic && d.facts.some((f) => constraintOfFact(f)?.rel !== "eq")) {
    const [l, r] = p.args;
    const halves = [op("le", l, r), op("le", r, l)];
    const proofs = [];
    for (const h of halves) {
      const dh = decideLinear(kb, h, except);
      if (!dh || !dh.value) return null;
      proofs.push(linearProof(h, dh));
    }
    return { prop: p, kind: "decider", label: "Antisymmetry of \u2264: a \u2264 b \u2227 b \u2264 a \u21D2 a = b", children: proofs };
  }
  if (d.by === BY_INTEGERS) return roundingStep(kb, p, except);
  return null;
}
function transitivity(p, facts) {
  const goal = canonicalOf(p);
  if (goal.t !== "op" || !["lt", "le", "eq"].includes(goal.op) || !facts.length) return null;
  const links = facts.map((f) => ({ f, rel: canonicalOf(f.prop) }));
  if (links.some(({ rel: rel2 }) => rel2.t !== "op" || !["lt", "le", "eq"].includes(rel2.op))) return null;
  if (goal.op === "eq" !== links.every(({ rel: rel2 }) => rel2.op === "eq")) return null;
  const [start, end] = goal.args;
  const value = (t) => t.t === "num" ? Number(t.p) / Number(t.q) : null;
  const ordered = [];
  const used = /* @__PURE__ */ new Set();
  let strict = false;
  let at = start;
  const numeric = (from, to) => {
    const a = value(from);
    const b = value(to);
    if (a === null || b === null || a > b || a === b && key(from) !== key(to)) return false;
    if (a === b) return true;
    const rel2 = goal.args[0].t === "num" ? op("gt", to, from) : op("lt", from, to);
    ordered.push({ prop: rel2, kind: "decider", label: "Exact computation", children: [] });
    strict = true;
    return goal.op !== "eq";
  };
  for (let guard = 0; key(at) !== key(end) && guard <= links.length + 1; guard++) {
    let found = -1;
    let next = at;
    links.forEach(({ rel: rel2 }, i) => {
      if (found >= 0 || used.has(i)) return;
      const r = rel2;
      if (key(r.args[0]) === key(at)) [found, next] = [i, r.args[1]];
      else if (r.op === "eq" && key(r.args[1]) === key(at)) [found, next] = [i, r.args[0]];
    });
    if (found < 0) {
      const firstNumeric = links.find(({ rel: rel2 }, i) => !used.has(i) && value(rel2.args[0]) !== null);
      if (!ordered.length && firstNumeric && numeric(at, firstNumeric.rel.args[0])) {
        at = firstNumeric.rel.args[0];
        continue;
      }
      if (used.size === links.length && numeric(at, end)) {
        at = end;
        break;
      }
      return null;
    }
    used.add(found);
    if (links[found].rel.op === "lt") strict = true;
    ordered.push(links[found].f.proof);
    at = next;
  }
  if (key(at) !== key(end) || used.size !== links.length || ordered.length < 2) return null;
  if (goal.op === "lt" && !strict) return null;
  if (goal.args[0].t === "num") ordered.reverse();
  const kinds = new Set(links.map(({ rel: rel2 }) => rel2.op));
  if (strict) kinds.add("lt");
  const statement = goal.op === "eq" ? "Transitivity of =: a = b \u2227 b = c \u21D2 a = c" : !kinds.has("lt") ? "Transitivity of \u2264: a \u2264 b \u2227 b \u2264 c \u21D2 a \u2264 c" : kinds.size === 1 ? "Transitivity of <: a < b \u2227 b < c \u21D2 a < c" : "Transitivity of order: a < b \u2227 b \u2264 c \u21D2 a < c";
  if (goal.op !== "le" || !strict) return { prop: p, kind: "decider", label: statement, children: ordered };
  const strictGoal = goal.args[0].t === "num" ? op("gt", end, start) : op("lt", start, end);
  const chain = { prop: strictGoal, kind: "decider", label: statement, children: ordered };
  return { prop: p, kind: "decider", label: "Strict implies weak: a < b \u21D2 a \u2264 b", children: [chain] };
}
function roundingStep(kb, p, except) {
  const c = constraintOf(p);
  if (!c || c.rel !== "lt" && c.rel !== "le" || !c.f.c.size) return null;
  let den = 1n;
  for (const v of c.f.c.values()) den = lcm(den, v.q);
  let g = 0n;
  for (const v of c.f.c.values()) g = gcd2(g, v.p * (den / v.q));
  const [, first] = c.f.c.entries().next().value;
  const upper = first.p > 0n;
  const f = scale(c.f, q(upper ? den : -den, g));
  const bound = neg2(f.k);
  const K = c.rel === "lt" ? upper ? ceilQ(bound) - 1n : floorQ(bound) + 1n : upper ? floorQ(bound) : ceilQ(bound);
  const F = formTerm(f);
  if (!F) return null;
  const int = proveMembership(kb, op("in", F, { t: "set", name: "Z" })) ?? kb.facts.get(key(op("in", F, { t: "set", name: "Z" })))?.proof;
  if (!int) return null;
  const n2 = (x) => ({ t: "num", p: x, q: 1n });
  const relaxed = upper ? op("lt", F, n2(K + 1n)) : op("gt", F, n2(K - 1n));
  const dr = decideLinear(kb, relaxed, except, true);
  if (!dr || !dr.value) return null;
  const rule = upper ? `Integer rounding: n \u2208 \u2124 \u2227 n < ${K + 1n} \u21D2 n \u2264 ${K}` : `Integer rounding: n \u2208 \u2124 \u2227 n > ${K - 1n} \u21D2 n \u2265 ${K}`;
  const shown = upper ? op("le", F, n2(K)) : op("ge", F, n2(K));
  const step2 = { prop: shown, kind: "decider", label: rule, children: [int, linearProof(relaxed, dr)] };
  if (key(canonicalOf(shown)) === key(canonicalOf(p))) return { ...step2, prop: p };
  return { prop: p, kind: "decider", label: `${BY}: a consequence of it`, children: [step2] };
}
function canonicalOf(t) {
  if (t.t === "op" && t.op === "gt") return op("lt", t.args[1], t.args[0]);
  if (t.t === "op" && t.op === "ge") return op("le", t.args[1], t.args[0]);
  return t;
}
function formTerm(f) {
  let t = null;
  for (const [x, cx] of f.c) {
    const a = atomTerms.get(x);
    if (!a) return null;
    const one = cx.p === 1n && cx.q === 1n;
    const minusOne = cx.p === -1n && cx.q === 1n;
    const coef = { t: "num", p: cx.p < 0n ? -cx.p : cx.p, q: cx.q };
    const part = one || minusOne ? a : op("mul", coef, a);
    if (!t) t = cx.p < 0n ? op("neg", part) : part;
    else t = op(cx.p < 0n ? "sub" : "add", t, part);
  }
  return t;
}
function linearProof(prop, d) {
  if (d.value && d.facts.length === 1 && key(canonicalOf(d.facts[0].prop)) === key(canonicalOf(prop))) return d.facts[0].proof;
  const steps = d.explain?.();
  if (steps) return { ...steps, prop: d.value ? prop : steps.prop };
  return { prop, kind: "decider", label: d.by, children: d.facts.map((f) => f.proof) };
}

// src/core/signs.ts
var ZERO3 = { t: "num", p: 0n, q: 1n };
var ONE2 = { t: "num", p: 1n, q: 1n };
function signProp(t, s) {
  switch (s) {
    case "pos":
      return op("lt", ZERO3, t);
    case "neg":
      return op("lt", t, ZERO3);
    case "nonneg":
      return op("le", ZERO3, t);
    case "nonpos":
      return op("le", t, ZERO3);
    case "nonzero":
      return op("not", op("eq", t, ZERO3));
  }
}
var FLIP = { pos: "neg", neg: "pos", nonneg: "nonpos", nonpos: "nonneg", nonzero: "nonzero" };
function computed(kb, p) {
  const d = decide(p);
  if (d) return d.value ? { prop: p, kind: "decider", label: d.by, children: [] } : null;
  const lin = decideLinear(kb, p);
  return lin && lin.value ? linearProof(p, lin) : null;
}
function real(kb, t) {
  const p = op("in", t, { t: "set", name: "R" });
  const f = kb.facts.get(key(p));
  return f ? f.proof : proveMembership(kb, p);
}
function proveSign(kb, t, s, depth = 0) {
  if (depth > 12) return null;
  const goal = signProp(t, s);
  const shown = s === "pos" ? op("gt", t, ZERO3) : s === "nonneg" ? op("ge", t, ZERO3) : goal;
  const direct = computed(kb, goal);
  if (direct) return direct.kind === "decider" && key(direct.prop) === key(goal) ? { ...direct, prop: shown } : direct;
  const node = (rule, ...children) => ({ prop: shown, kind: "decider", label: rule, children });
  const sub2 = (u, su) => proveSign(kb, u, su, depth + 1);
  const firstOf = (options, rule) => {
    for (const parts of options) {
      const proofs = [];
      for (const [u, su] of parts) {
        const pr = sub2(u, su);
        if (!pr) break;
        proofs.push(pr);
      }
      if (proofs.length === parts.length) return node(rule(parts.map(([, su]) => su)), ...proofs);
    }
    return null;
  };
  const binary = (name, result) => (signs) => `${name}: ${rel("a", signs[0])} \u2227 ${rel("b", signs[1])} \u21D2 ${rel(result, s)}`;
  const weaker = () => {
    const rule = (signs) => `Weaker sign: ${rel("a", signs[0])} \u21D2 ${rel("a", s)}`;
    if (s === "nonneg") return firstOf([[[t, "pos"]]], rule);
    if (s === "nonpos") return firstOf([[[t, "neg"]]], rule);
    if (s === "nonzero") return firstOf([[[t, "pos"]], [[t, "neg"]]], rule);
    return null;
  };
  if (t.t !== "op") return null;
  const [a, b] = t.args;
  switch (t.op) {
    case "neg":
      return firstOf([[[a, FLIP[s]]]], (signs) => `Sign of the opposite: ${rel("a", signs[0])} \u21D2 ${rel("-a", s)}`);
    case "sub":
      return proveSign(kb, op("add", a, op("neg", b)), s, depth + 1);
    case "add": {
      const rule = binary("Rule of signs for sums", "a + b");
      switch (s) {
        case "pos":
          return firstOf([[[a, "pos"], [b, "nonneg"]], [[a, "nonneg"], [b, "pos"]]], rule);
        case "neg":
          return firstOf([[[a, "neg"], [b, "nonpos"]], [[a, "nonpos"], [b, "neg"]]], rule);
        case "nonneg":
          return firstOf([[[a, "nonneg"], [b, "nonneg"]]], rule);
        case "nonpos":
          return firstOf([[[a, "nonpos"], [b, "nonpos"]]], rule);
        case "nonzero":
          return weaker();
      }
      return null;
    }
    case "mul":
    case "div": {
      const loose = t.op === "mul";
      const rule = loose ? binary("Rule of signs for products", "a\xB7b") : binary("Rule of signs for quotients", "a/b");
      switch (s) {
        case "pos":
          return firstOf([[[a, "pos"], [b, "pos"]], [[a, "neg"], [b, "neg"]]], rule);
        case "neg":
          return firstOf([[[a, "pos"], [b, "neg"]], [[a, "neg"], [b, "pos"]]], rule);
        case "nonneg":
          return firstOf([
            [[a, "nonneg"], [b, loose ? "nonneg" : "pos"]],
            [[a, "nonpos"], [b, loose ? "nonpos" : "neg"]]
          ], rule);
        case "nonpos":
          return firstOf([
            [[a, "nonneg"], [b, loose ? "nonpos" : "neg"]],
            [[a, "nonpos"], [b, loose ? "nonneg" : "pos"]]
          ], rule);
        case "nonzero":
          return firstOf([[[a, "nonzero"], [b, "nonzero"]]], rule);
      }
      return null;
    }
    case "pow": {
      if (b.t !== "num" || b.q !== 1n || b.p < 0n) return null;
      const power = `a${superscript(b.p)}`;
      if (b.p === 0n) return s === "pos" || s === "nonneg" || s === "nonzero" ? node("Zero exponent: a\u2070 = 1") : null;
      if (b.p % 2n === 1n) return firstOf([[[a, s]]], () => `Sign of an odd power: ${rel("a", s)} \u21D2 ${rel(power, s)}`);
      const r = real(kb, a);
      if (!r) return null;
      const nonneg = () => ({ ...node(`Sign of an even power: a \u2208 \u211D \u21D2 ${power} \u2265 0`, r), prop: op("ge", t, ZERO3) });
      if (s === "nonneg") return nonneg();
      if (s === "pos" || s === "nonzero") {
        const nz = sub2(a, "nonzero");
        return nz ? node(`Sign of an even power: ${power} \u2265 0 \u2227 a \u2260 0 \u21D2 ${rel(power, s)}`, nonneg(), nz) : null;
      }
      return null;
    }
    case "fn:abs": {
      const nonneg = () => ({ ...node("Sign of an absolute value: |a| \u2265 0"), prop: op("ge", t, ZERO3) });
      if (s === "nonneg") return nonneg();
      if (s === "pos" || s === "nonzero") {
        const nz = sub2(a, "nonzero");
        return nz ? node(`Sign of an absolute value: |a| \u2265 0 \u2227 a \u2260 0 \u21D2 ${rel("|a|", s)}`, nonneg(), nz) : null;
      }
      return null;
    }
    case "fn:sqrt": {
      const nonneg = () => ({ ...node("Sign of a square root: \u221Aa \u2265 0"), prop: op("ge", t, ZERO3) });
      if (s === "nonneg") return nonneg();
      if (s === "pos" || s === "nonzero") {
        const p = sub2(a, "pos");
        return p ? node(`Sign of a square root: \u221Aa \u2265 0 \u2227 a > 0 \u21D2 ${rel("\u221Aa", s)}`, nonneg(), p) : null;
      }
      return null;
    }
    case "fn:exp": {
      if (s !== "pos" && s !== "nonneg" && s !== "nonzero") return null;
      const r = real(kb, a);
      return r ? node(`Sign of the exponential: a \u2208 \u211D \u21D2 ${rel("exp(a)", s)}`, r) : null;
    }
    case "fn:ln": {
      const above = () => computed(kb, op("lt", ONE2, a));
      const below = () => computed(kb, op("lt", a, ONE2));
      const rule = (premise) => `Sign of the logarithm: ${premise} \u21D2 ${rel("ln(a)", s)}`;
      if (s === "pos" || s === "nonneg") {
        const p2 = above();
        return p2 ? node(rule("a > 1"), p2) : null;
      }
      if (s === "neg" || s === "nonpos") {
        const p2 = below();
        return p2 ? node(rule("a < 1"), p2) : null;
      }
      const p = above();
      if (p) return node(rule("a > 1"), p);
      const q3 = below();
      return q3 ? node(rule("a < 1"), q3) : null;
    }
  }
  return weaker();
}
function rel(x, s) {
  return `${x} ${{ pos: ">", neg: "<", nonneg: "\u2265", nonpos: "\u2264", nonzero: "\u2260" }[s]} 0`;
}
function superscript(n2) {
  return [...n2.toString()].map((d) => "\u2070\xB9\xB2\xB3\u2074\u2075\u2076\u2077\u2078\u2079"[Number(d)]).join("");
}
function decideBySigns(kb, p) {
  if (p.t !== "op") return null;
  const isZero2 = (u) => u.t === "num" && u.p === 0n;
  const diff = (l2, r2) => isZero2(l2) ? r2 : isZero2(r2) ? l2 : op("sub", r2, l2);
  const strict = (l2, r2) => isZero2(r2) && !isZero2(l2) ? "neg" : "pos";
  const loose = (l2, r2) => isZero2(r2) && !isZero2(l2) ? "nonpos" : "nonneg";
  let t;
  let s;
  let negated = false;
  const [l, r] = p.args;
  switch (p.op) {
    case "lt":
      [t, s] = [diff(l, r), strict(l, r)];
      break;
    case "le":
      [t, s] = [diff(l, r), loose(l, r)];
      break;
    case "eq":
      [t, s, negated] = [diff(l, r), "nonzero", true];
      break;
    // l = r is false if r - l ≠ 0
    case "not": {
      const i = p.args[0];
      if (i.t !== "op" || i.op !== "eq") return null;
      [t, s] = [diff(i.args[0], i.args[1]), "nonzero"];
      break;
    }
    default:
      return null;
  }
  const yes = proveSign(kb, t, s);
  if (yes) return { value: !negated, proof: relabel(yes, negated ? op("not", p) : p) };
  if (negated) return null;
  const OPPOSITE = { pos: "nonpos", nonneg: "neg", neg: "nonneg", nonpos: "pos" };
  const opposite = OPPOSITE[s] ?? null;
  const no = opposite && proveSign(kb, t, opposite);
  return no ? { value: false, proof: relabel(no, op("not", p)) } : null;
}
function relabel(proof, prop) {
  return key(proof.prop) === key(prop) ? proof : { ...proof, prop };
}

// src/core/witness.ts
var REALS = [0n, 1n, -1n, 2n, -2n, 3n, -3n, 10n, -10n].map((n2) => num(n2)).concat([num(1n, 2n), num(-1n, 2n), num(1n, 3n)]);
var CANDIDATES = {
  N: [0n, 1n, 2n, 3n, 10n].map((n2) => num(n2)),
  Z: [0n, 1n, -1n, 2n, -2n, 3n, -3n, 10n, -10n].map((n2) => num(n2)),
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
    const at = (k, n2) => num(a.p * b.q * (n2 - k) + b.p * a.q * k, a.q * b.q * n2);
    return [a, b, at(1n, 2n), at(1n, 4n), at(3n, 4n), at(1n, 3n)];
  }
  return null;
}
function findWitnesses(kb, prop) {
  const isGeneric = (n2) => kb.symbols.get(n2)?.kind === "generic";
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
  for (const n2 of names) {
    const decl = relevant2.find((h) => h.t === "op" && h.op === "in" && h.args[0].t === "sym" && h.args[0].name === n2);
    const pool = decl && decl.t === "op" ? candidatesFor(decl.args[1]) : null;
    if (!pool) return null;
    pools.push(pool);
  }
  let whenTrue = null;
  let whenFalse = null;
  const indices = names.map(() => 0);
  for (let count = 0; count < MAX_COMBINATIONS; count++) {
    const values = new Map(names.map((n2, i2) => [n2, pools[i2][indices[i2]]]));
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
    const cl = proveMembership(kb, g) ?? signProof(kb, g);
    if (cl) {
      for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [cl, ...ps]];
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
  return locatedList(kb, [fact]);
}
function locatedList(kb, facts) {
  const groups = [];
  for (const f of facts) {
    const ns = sources(f.proof);
    const text = show(f.proof.kind === "hyp" ? f.proof.prop : f.prop);
    const where = ns.length ? ` ${f.proof.kind === "hyp" ? "in" : "from"} ${formatRefs(kb.refStyle, ns)}` : "";
    const last = groups[groups.length - 1];
    if (last && last.where === where) last.texts.push(text);
    else groups.push({ texts: [text], where });
  }
  const and = (xs) => xs.length < 2 ? xs.join("") : `${xs.slice(0, -1).join(", ")} and ${xs[xs.length - 1]}`;
  return and(groups.map((g) => `${and(g.texts)}${g.where}`));
}
function checkConsistency(kb, f) {
  const p = f.prop;
  const d = decide(p);
  if (d && !d.value) throw new Contradiction(f, `is false (${lower(d.by)})`, null);
  const lin = decideLinear(kb, p, f);
  if (lin && !lin.value && !lin.facts.length) throw new Contradiction(f, `is false (${lower(lin.by)})`, null);
  if (lin && !lin.value) {
    const method = lower(lin.by.split(":")[0]);
    throw new Contradiction(f, `contradicts ${locatedList(kb, lin.facts)} (${method})`, lin.facts[0]?.proof ?? null);
  }
  if (p.t === "op" && p.op === "not") {
    const inner = p.args[0];
    const known = kb.facts.get(key(inner));
    if (known) throw new Contradiction(f, `contradicts ${located(kb, known)}`, known.proof);
    const di = decide(inner);
    if (di && di.value) throw new Contradiction(f, `contradicts ${show(inner)}, which is true (${lower(di.by)})`, null);
  } else {
    const neg3 = kb.facts.get(key(op("not", p)));
    if (neg3) throw new Contradiction(f, `contradicts its negation ${located(kb, neg3)}`, neg3.proof);
  }
}
function factorsOf(t) {
  const out = [];
  const walk2 = (u) => {
    if (u.t === "op" && u.op === "mul") return u.args.forEach(walk2);
    if (u.t === "op" && u.op === "neg") return walk2(u.args[0]);
    const [e, n2] = u.t === "op" ? u.args : [];
    if (u.t === "op" && u.op === "pow" && n2.t === "num" && n2.q === 1n && n2.p > 0n) return walk2(e);
    if (symbolsOf(u).size === 0) return;
    if (!out.some((v) => key(v) === key(u))) out.push(u);
  };
  if (!(t.t === "op" && (t.op === "mul" || t.op === "pow" || t.op === "neg"))) return null;
  walk2(t);
  return out;
}
function zeroProductFacts(p) {
  const isZero2 = (t) => t.t === "num" && t.p === 0n;
  const negated = p.t === "op" && p.op === "not";
  const rel2 = negated ? p.args[0] : p;
  if (rel2.t !== "op" || rel2.op !== "eq") return [];
  const [l, r] = rel2.args;
  const product = isZero2(r) ? l : isZero2(l) ? r : null;
  if (!product) return [];
  const factors = factorsOf(product);
  if (!factors || factors.length === 0) return [];
  const zero = { t: "num", p: 0n, q: 1n };
  if (negated) {
    if (factors.length === 1 && key(factors[0]) === key(product)) return [];
    return factors.map((a) => ({ prop: op("not", op("eq", a, zero)), rule: "Zero product rule: a\xB7b \u2260 0 \u21D2 a \u2260 0 \u2227 b \u2260 0" }));
  }
  if (mayHaveZeroConstant(product)) return [];
  if (factors.length > 1) {
    const or = factors.map((a) => op("eq", a, zero)).reduce((acc, e) => op("or", acc, e));
    return [{ prop: or, rule: "Zero product rule: a\xB7b = 0 \u21D2 a = 0 \u2228 b = 0" }];
  }
  if (key(factors[0]) === key(product)) return [];
  return [{ prop: op("eq", factors[0], zero), rule: "Zero product rule: a\u207F = 0 \u21D2 a = 0" }];
}
function mayHaveZeroConstant(t) {
  if (t.t === "num") return t.p === 0n;
  if (t.t !== "op") return false;
  if (t.op === "mul" || t.op === "neg") return t.args.some(mayHaveZeroConstant);
  if (t.op === "pow") return mayHaveZeroConstant(t.args[0]);
  return symbolsOf(t).size === 0;
}
function assertFact(kb, prop, proof) {
  const queue = [{ prop: canonical(prop), proof }];
  let steps = 0;
  while (queue.length > 0) {
    const f = queue.shift();
    const p = f.prop;
    if (p.t === "op" && p.op === "and") {
      const flat = (t) => t.t === "op" && t.op === "and" ? t.args.flatMap(flat) : [t];
      const parts = flat(p);
      const asWritten = flat(f.proof.prop);
      const written = asWritten.length === parts.length ? asWritten : parts;
      for (const [i, part] of parts.entries()) {
        const proof2 = f.proof.kind === "hyp" ? { ...f.proof, prop: written[i] } : { prop: part, kind: "decider", label: "Part of a conjunction", children: [f.proof] };
        queue.push({ prop: part, proof: proof2 });
      }
      continue;
    }
    if (p.t === "op" && p.op === "subsetneq") {
      const [a, b] = p.args;
      for (const part of [op("subseteq", a, b), op("not", op("eq", a, b))]) {
        queue.push({ prop: part, proof: { prop: part, kind: "decider", label: "Definition of a strict inclusion: A \u228A B \u21D4 A \u2286 B \u2227 A \u2260 B", children: [f.proof] } });
      }
    }
    for (const z of zeroProductFacts(p)) {
      queue.push({ prop: z.prop, proof: { prop: z.prop, kind: "decider", label: z.rule, children: [f.proof] } });
    }
    if (p.t === "op" && p.op === "in" && p.args[1].t === "op" && p.args[1].op === "finite" && p.args[1].args.length === 1) {
      const eq = op("eq", p.args[0], p.args[1].args[0]);
      queue.push({ prop: eq, proof: { prop: eq, kind: "decider", label: "Elements of a finite set: x \u2208 {a} \u21D2 x = a", children: [f.proof] } });
    }
    const inner = p.t === "op" && p.op === "not" ? p.args[0] : null;
    if (inner && inner.t === "op" && inner.op === "in" && inner.args[1].t === "op" && inner.args[1].op === "finite") {
      const [x, set] = inner.args;
      for (const e of set.args) {
        const ne = op("not", op("eq", x, e));
        queue.push({ prop: ne, proof: { prop: ne, kind: "decider", label: "Elements of a finite set: x \u2209 {a, b, \u2026} \u21D2 x \u2260 a \u2227 x \u2260 b \u2227 \u2026", children: [f.proof] } });
      }
    }
    if (p.t === "op" && p.op === "in" && p.args[1].t === "op" && ["icc", "ico", "ioc", "ioo"].includes(p.args[1].op)) {
      const [x, interval] = p.args;
      const [a, b] = interval.args;
      const closedLeft = interval.op === "icc" || interval.op === "ico";
      const closedRight = interval.op === "icc" || interval.op === "ioc";
      const infinite2 = (t) => t.t === "op" && (t.op === "inf" || t.op === "neg" && t.args[0].t === "op" && t.args[0].op === "inf");
      const written = `${closedLeft && !infinite2(a) ? "[" : "]"}${infinite2(a) ? "-\u221E" : "a"}, ${infinite2(b) ? "+\u221E" : "b"}${closedRight && !infinite2(b) ? "]" : "["}`;
      const bounds = [];
      if (!infinite2(a)) bounds.push(op(closedLeft ? "le" : "lt", a, x));
      if (!infinite2(b)) bounds.push(op(closedRight ? "le" : "lt", x, b));
      const statement = [
        !infinite2(a) ? closedLeft ? "a \u2264 x" : "a < x" : null,
        !infinite2(b) ? closedRight ? "x \u2264 b" : "x < b" : null
      ].filter(Boolean).join(" \u2227 ");
      for (const bound of bounds) {
        queue.push({ prop: bound, proof: { prop: bound, kind: "decider", label: `Definition of an interval: x \u2208 ${written} \u21D2 ${statement}`, children: [f.proof] } });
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
          queue.push({ prop: concl, proof: { prop: concl, kind: th.admitted ? "admitted" : "thm", label: th.name, rule: theoremRule(th), children: ordered } });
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
    const cl = proveMembership(kb, g) ?? signProof(kb, g);
    if (cl) {
      yield [s, cl];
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
    const free = premises.reduce((n2, pr) => n2 + countVars(substitute(pr, u)), 0);
    candidates.push({ th, concl, premises, u, free });
  }
  candidates.sort((x, y) => x.free - y.free);
  for (const { th, concl, premises, u } of candidates) {
    for (const [s2, proofs] of solveAll(kb, premises, u, depth - 1, nextPath, search)) {
      yield [s2, { prop: substitute(concl, s2), kind: th.admitted ? "admitted" : "thm", label: th.name, rule: theoremRule(th), children: proofs }];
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
function signProof(kb, g) {
  const d = decideBySigns(kb, g);
  return d && d.value ? d.proof : null;
}
function signsOf(kb, p) {
  const terms = opaqueTerms(p);
  if (!terms.length) return null;
  let trial = null;
  for (const t of terms) {
    for (const sign2 of [op("le", { t: "num", p: 0n, q: 1n }, t), op("lt", { t: "num", p: 0n, q: 1n }, t)]) {
      if (kb.facts.has(key(sign2))) continue;
      const proof = prove(kb, sign2);
      if (!proof) continue;
      trial ?? (trial = kb.clone());
      try {
        assertFact(trial, sign2, proof);
      } catch {
        return null;
      }
    }
  }
  return trial;
}
function decideFiniteMembership(kb, x, set) {
  if (isGround(x) && x.t !== "sym" && !hasObjects(x)) return null;
  if (set.t !== "op" || set.op !== "finite" || set.args.length === 0) return null;
  const differences = [];
  for (const e of set.args) {
    const same = decideProp(kb, op("eq", x, e));
    if (same.value === "True" && same.proof) {
      const prop2 = op("in", x, set);
      return { value: "True", proof: { prop: prop2, kind: "decider", label: "Elements of a finite set: x = a \u21D2 x \u2208 {a, b, \u2026}", children: [{ ...same.proof, prop: op("eq", x, e) }] } };
    }
    const differ = decideProp(kb, op("not", op("eq", x, e)));
    if (differ.value !== "True" || !differ.proof) return null;
    differences.push(differ.proof);
  }
  const prop = op("not", op("in", x, set));
  return { value: "False", proof: { prop, kind: "decider", label: "Elements of a finite set: x \u2260 a \u2227 x \u2260 b \u2227 \u2026 \u21D2 x \u2209 {a, b, \u2026}", children: differences } };
}
function decideIntervalMembership(kb, x, set) {
  if (!hasObjects(x) || set.t !== "op" || !["icc", "ico", "ioc", "ioo"].includes(set.op)) return null;
  const [a, b] = set.args;
  const infinite2 = (t) => t.t === "op" && (t.op === "inf" || t.op === "neg" && t.args[0].t === "op" && t.args[0].op === "inf");
  const bounds = [];
  if (!infinite2(a)) bounds.push(set.op === "icc" || set.op === "ico" ? op("le", a, x) : op("lt", a, x));
  if (!infinite2(b)) bounds.push(set.op === "icc" || set.op === "ioc" ? op("le", x, b) : op("lt", x, b));
  if (bounds.length === 0) return null;
  const rule = "Definition of an interval: x \u2208 [a, b] \u21D4 a \u2264 x \u2227 x \u2264 b";
  const proofs = [];
  for (const bound of bounds) {
    const d = decideProp(kb, bound);
    if (d.value === "False" && d.proof) {
      const prop = op("not", op("in", x, set));
      const [l, r] = bound.args;
      const opposite = canonical(bound.t === "op" && bound.op === "le" ? op("lt", r, l) : op("le", r, l));
      const only = d.proof.children.length === 1 ? d.proof.children[0] : null;
      const step2 = only && key(canonical(only.prop)) === key(opposite) ? only : { ...d.proof, prop: opposite };
      return { value: "False", proof: { prop, kind: "decider", label: rule, children: [step2] } };
    }
    if (d.value !== "True" || !d.proof) return null;
    proofs.push(d.proof);
  }
  return { value: "True", proof: { prop: op("in", x, set), kind: "decider", label: rule, children: proofs } };
}
function hasObjects(t) {
  return t.t === "sym" || t.t === "op" && t.args.some(hasObjects);
}
function casesOf(fact) {
  if (fact.t === "op" && fact.op === "or") {
    const members = (t) => t.t === "op" && t.op === "or" ? t.args.flatMap(members) : [t];
    const cases2 = members(fact);
    return hasObjects(fact) && cases2.length <= MAX_CASES ? cases2 : null;
  }
  if (fact.t !== "op" || fact.op !== "in" || !hasObjects(fact.args[0])) return null;
  const [x, set] = fact.args;
  const parts = (t) => t.t === "op" && t.op === "union" ? t.args.flatMap(parts) : [t];
  const cases = parts(set).flatMap((u) => u.t === "op" && u.op === "finite" ? u.args.map((e) => op("eq", x, e)) : [op("in", x, u)]);
  return cases.length >= 2 && cases.length <= MAX_CASES ? cases : null;
}
var MAX_CASES = 8;
function decideByCases(kb, p, written = p) {
  const objects = new Set(objectsOf(p));
  for (const fact of kb.facts.values()) {
    const cases = casesOf(fact.prop);
    if (!cases) continue;
    const about = fact.prop.t === "op" && fact.prop.op === "in" ? fact.prop.args[0] : fact.prop;
    if (!objectsOf(about).some((o) => objects.has(o))) continue;
    const flatOr = (t) => t.t === "op" && t.op === "or" ? t.args.flatMap(flatOr) : [t];
    const asWritten = fact.proof.kind === "hyp" && fact.prop.t === "op" && fact.prop.op === "or" ? flatOr(fact.proof.prop) : [];
    const shownCase = (i) => asWritten.length === cases.length ? asWritten[i] : cases[i];
    const children = [fact.proof];
    let value = null;
    let decided = true;
    for (const [i, c] of cases.entries()) {
      const trial = kb.clone();
      trial.facts.delete(key(fact.prop));
      try {
        assertFact(trial, c, { prop: shownCase(i), kind: "hyp", label: "case", children: [] });
      } catch (e) {
        if (!(e instanceof Contradiction)) throw e;
        children.push({ prop: c, kind: "decider", label: `impossible: ${lower(e.reason)}`, text: `case ${show(shownCase(i))}`, children: [] });
        continue;
      }
      const [cx, cv] = c.t === "op" ? c.args : [];
      const value0 = c.t === "op" && c.op === "eq" && cx.t === "sym" && !trial.facts.has(key(p)) ? decideProp(trial, replaceObject(p, cx.name, cv)) : null;
      const a = value0 && (value0.value === "True" || value0.value === "False") && value0.proof && cx.t === "sym" ? { ...value0, proof: { prop: value0.value === "True" ? p : op("not", p), kind: "decider", label: `${cx.name} replaced by ${show(cv)}`, children: [{ ...value0.proof, prop: value0.value === "True" ? replaceObject(p, cx.name, cv) : op("not", replaceObject(p, cx.name, cv)) }] } } : decideProp(trial, p);
      if (a.value === "False" && !a.proof && a.refutation) {
        const r = a.refutation;
        a.proof = { prop: op("not", p), kind: "decider", label: `assuming ${show(p)} leads to ${show(r.fact.prop)}, which ${r.reason}`, children: [r.fact.proof] };
      }
      if (a.value !== "True" && a.value !== "False" || !a.proof || value !== null && a.value !== value) {
        decided = false;
        break;
      }
      value = a.value;
      const shown = a.value === "True" ? p : op("not", p);
      children.push({ ...a.proof, prop: shown, text: `case ${show(shownCase(i))}: ${show(a.value === "True" ? written : op("not", written))}` });
    }
    if (!decided || value === null) continue;
    const proved = value === "True" ? p : op("not", p);
    const named = fact.proof.kind === "hyp" ? fact.proof.prop : fact.prop;
    return { value, proof: { prop: proved, kind: "decider", label: `Reasoning by cases: ${show(named)}`, children } };
  }
  return null;
}
function replaceObject(t, name, value) {
  if (t.t === "sym") return t.name === name ? value : t;
  return t.t === "op" ? { ...t, args: t.args.map((a) => replaceObject(a, name, value)) } : t;
}
function objectsOf(t) {
  return t.t === "sym" ? [t.name] : t.t === "op" ? t.args.flatMap(objectsOf) : [];
}
var lower = (s) => s.charAt(0).toLowerCase() + s.slice(1);
function decideProp(kb, prop) {
  const p = canonical(prop);
  const known = kb.facts.get(key(p));
  if (known) return { value: "True", proof: known.proof };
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
      case "in": {
        const byElements = decideFiniteMembership(kb, p.args[0], p.args[1]) ?? decideIntervalMembership(kb, p.args[0], p.args[1]);
        if (byElements) return byElements;
        break;
      }
    }
  }
  if (isGround(p)) {
    const d = decide(p);
    if (d) return { value: d.value ? "True" : "False", proof: deciderProof(p, d.by) };
    const lin = decideLinear(kb, p);
    if (lin) return { value: lin.value ? "True" : "False", proof: linearProof(p, lin) };
    const cl = proveMembership(kb, p);
    if (cl) return { value: "True", proof: cl };
    const bySigns = decideBySigns(kb, p);
    if (bySigns) return { value: bySigns.value ? "True" : "False", proof: bySigns.proof };
    const signs = signsOf(kb, p);
    if (signs) {
      const withSigns = decideLinear(signs, p);
      if (withSigns) return { value: withSigns.value ? "True" : "False", proof: linearProof(p, withSigns) };
    }
  }
  const proof = prove(kb, p);
  if (proof) return { value: "True", proof };
  const negProof = prove(kb, op("not", p));
  if (negProof) return { value: "False", proof: negProof };
  if (isGround(p)) {
    const byCases = decideByCases(kb, p, prop);
    if (byCases) return byCases;
  }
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
function theoremRule(th) {
  return `${th.title}${th.admitted ? " (admitted)" : ""}: ${th.statement}`;
}
function makeTheorem(name, title, vars, body, forward, admitted) {
  const toVar = (t) => {
    if (t.t === "sym" && vars.includes(t.name)) return { t: "var", name: t.name };
    if (t.t === "op") return { t: "op", op: t.op, args: t.args.map(toVar) };
    return t;
  };
  const b = canonical(toVar(body));
  const flatten = (t) => t.t === "op" && t.op === "and" ? t.args.flatMap(flatten) : [t];
  const statement = show(body);
  if (b.t === "op" && b.op === "implies") {
    return { name, title, premises: flatten(b.args[0]), conclusion: b.args[1], forward, admitted, statement };
  }
  return { name, title, premises: [], conclusion: b, forward, admitted, statement };
}

// src/core/realroots.ts
var gcd3 = (a, b) => {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
};
var q2 = (p, d = 1n) => {
  if (d < 0n) [p, d] = [-p, -d];
  const g = gcd3(p, d) || 1n;
  return { p: p / g, q: d / g };
};
var add3 = (a, b) => q2(a.p * b.q + b.p * a.q, a.q * b.q);
var sub = (a, b) => q2(a.p * b.q - b.p * a.q, a.q * b.q);
var mul3 = (a, b) => q2(a.p * b.p, a.q * b.q);
var div = (a, b) => q2(a.p * b.q, a.q * b.p);
var sign = (a) => a.p > 0n ? 1 : a.p < 0n ? -1 : 0;
var cmp4 = (a, b) => sign(sub(a, b));
var ZERO4 = q2(0n);
function trim(p) {
  const r = p.slice();
  while (r.length && r[r.length - 1].p === 0n) r.pop();
  return r;
}
function evaluate2(p, x) {
  let v = ZERO4;
  for (let i = p.length - 1; i >= 0; i--) v = add3(mul3(v, x), p[i]);
  return v;
}
function derivative(p) {
  return trim(p.slice(1).map((c, i) => mul3(c, q2(BigInt(i + 1)))));
}
function divide(a, b) {
  let rem = trim(a);
  const quo = new Array(Math.max(rem.length - b.length + 1, 0)).fill(ZERO4);
  const lead = b[b.length - 1];
  while (rem.length >= b.length && rem.length) {
    const k = rem.length - b.length;
    const c = div(rem[rem.length - 1], lead);
    quo[k] = c;
    rem = trim(rem.map((r, i) => i >= k && i - k < b.length ? sub(r, mul3(c, b[i - k])) : r));
  }
  return { quo: trim(quo), rem };
}
function polyGcd(a, b) {
  let [x, y] = [trim(a), trim(b)];
  while (y.length) [x, y] = [y, divide(x, y).rem];
  return x;
}
function sturm(p) {
  const seq = [p, derivative(p)];
  for (; ; ) {
    const r = divide(seq[seq.length - 2], seq[seq.length - 1]).rem;
    if (!r.length) return seq.filter((s) => s.length);
    seq.push(r.map((c) => q2(-c.p, c.q)));
  }
}
function variations(seq, x) {
  let count = 0;
  let last = 0;
  for (const s of seq) {
    let v;
    if (x === "inf") v = sign(s[s.length - 1]);
    else if (x === "-inf") v = sign(s[s.length - 1]) * ((s.length - 1) % 2 === 0 ? 1 : -1);
    else v = sign(evaluate2(s, x));
    if (v === 0) continue;
    if (last !== 0 && v !== last) count++;
    last = v;
  }
  return count;
}
function realRoots(highestFirst) {
  const P = trim(highestFirst.slice().reverse());
  const S = P.length > 1 ? divide(P, polyGcd(P, derivative(P))).quo : P;
  const seq = sturm(S);
  const countIn = (a, b) => variations(seq, a) - variations(seq, b);
  const count = S.length > 1 ? variations(seq, "-inf") - variations(seq, "inf") : 0;
  const lead = S[S.length - 1];
  let M = q2(1n);
  for (const c of S.slice(0, -1)) {
    const r = div(c, lead);
    const absR = q2(r.p < 0n ? -r.p : r.p, r.q);
    if (cmp4(absR, M) > 0) M = absR;
  }
  M = add3(M, q2(1n));
  const roots = [];
  const stack = count ? [[q2(-M.p, M.q), M]] : [];
  while (stack.length) {
    const [a, b] = stack.pop();
    const k = countIn(a, b);
    if (k === 0) continue;
    if (k === 1) {
      roots.push({ lo: a, hi: b, exact: sign(evaluate2(S, b)) === 0 ? b : null });
      continue;
    }
    const m = div(add3(a, b), q2(2n));
    stack.push([m, b], [a, m]);
  }
  roots.sort((u, v) => cmp4(u.lo, v.lo));
  const halve = (r) => {
    const m = div(add3(r.lo, r.hi), q2(2n));
    if (sign(evaluate2(S, m)) === 0) r.exact = m;
    else if (countIn(r.lo, m) === 1) r.hi = m;
    else r.lo = m;
  };
  return {
    count,
    roots,
    signAt: (x) => sign(evaluate2(P, x)),
    narrow(r, width) {
      for (let i = 0; i < 400 && !r.exact && cmp4(sub(r.hi, r.lo), width) >= 0; i++) halve(r);
    },
    separate(r, x) {
      for (let i = 0; i < 400 && !r.exact && cmp4(r.lo, x) < 0 && cmp4(x, r.hi) <= 0; i++) {
        if (sign(evaluate2(S, x)) === 0) r.exact = x;
        else halve(r);
      }
    },
    round(r, digits) {
      for (let i = 0; i < 2e3; i++) {
        if (r.exact) return roundSignificant(r.exact, digits);
        const a = roundSignificant(r.lo, digits);
        const b = roundSignificant(r.hi, digits);
        if (a.places === b.places && cmp4(a.value, b.value) === 0) return a;
        if (a.places === b.places) {
          const boundary = div(add3(a.value, b.value), q2(2n));
          if (cmp4(r.lo, boundary) < 0 && cmp4(boundary, r.hi) <= 0 && sign(evaluate2(S, boundary)) === 0) r.exact = boundary;
        }
        if (!r.exact) halve(r);
      }
      return null;
    }
  };
}
function roundSignificant(x, digits) {
  if (x.p === 0n) return { value: ZERO4, places: 0 };
  const abs2 = q2(x.p < 0n ? -x.p : x.p, x.q);
  let e = abs2.p / abs2.q === 0n ? 0 : (abs2.p / abs2.q).toString().length - 1;
  if (abs2.p / abs2.q === 0n) {
    let t = abs2;
    while (t.p / t.q === 0n) {
      t = mul3(t, q2(10n));
      e--;
    }
  }
  const places = digits - 1 - e;
  const scale2 = places >= 0 ? q2(10n ** BigInt(places)) : q2(1n, 10n ** BigInt(-places));
  const scaled = mul3(abs2, scale2);
  const twice = mul3(scaled, q2(2n));
  let k = (twice.p + twice.q) / (2n * twice.q);
  if (x.p < 0n) k = -k;
  return { value: div(q2(k), scale2), places: Math.max(places, 0) };
}

// src/core/solve.ts
var SolveError = class extends Error {
};
var INTERVAL_OPS2 = ["icc", "ioo", "ico", "ioc"];
async function approximateSet(t, digits) {
  if (t.t !== "op" || t.op === "inf" || t.op === "neg" && t.args[0].t === "op" && t.args[0].op === "inf") return t;
  const number = (e) => approximateNumber(e, digits);
  if (t.op === "finite") return op("finite", ...await Promise.all(t.args.map(number)));
  if (INTERVAL_OPS2.includes(t.op)) {
    const isInf2 = (b) => b.t === "op" && (b.op === "inf" || b.op === "neg" && b.args[0].t === "op" && b.args[0].op === "inf");
    return op(t.op, ...await Promise.all(t.args.map((b) => isInf2(b) ? b : number(b))));
  }
  if (["union", "inter", "setminus"].includes(t.op)) return op(t.op, ...await Promise.all(t.args.map((a) => approximateSet(a, digits))));
  return t;
}
function hasIrrational(t) {
  if (t.t !== "op") return false;
  if (t.op === "finite" || INTERVAL_OPS2.includes(t.op)) {
    return t.args.some((b) => b.t !== "num" && !(b.t === "op" && (b.op === "inf" || b.op === "neg" && b.args[0].t === "op" && b.args[0].op === "inf")));
  }
  return t.args.some(hasIrrational);
}
async function approximationOf(set) {
  if (!hasIrrational(set)) return null;
  try {
    return `\u2248 ${show(await approximateSet(set, 4))}`;
  } catch {
    return null;
  }
}
var RANK2 = { N: 0, Z: 1, Q: 2, R: 3, C: 4 };
var NAMES2 = ["N", "Z", "Q", "R", "C"];
var SYMBOL2 = { N: "\u2115", Z: "\u2124", Q: "\u211A", R: "\u211D", C: "\u2102" };
var n = (p, q3 = 1n) => fold({ t: "num", p, q: q3 });
var ZERO5 = n(0n);
var INF2 = op("inf");
var MINUS_INF = op("neg", INF2);
function subst(t, x, v) {
  if (t.t === "sym") return t.name === x ? v : t;
  if (t.t === "op") return { t: "op", op: t.op, args: t.args.map((a) => subst(a, x, v)) };
  return t;
}
function readable(t) {
  if (t.t === "op" && (t.op === "lt" || t.op === "le") && t.args[0].t === "num" && t.args[1].t !== "num") {
    return op(t.op === "lt" ? "gt" : "ge", t.args[1], t.args[0]);
  }
  return t;
}
var note = (text, label, children = []) => ({ prop: ZERO5, text, kind: "decider", label, children });
async function solve2(ctx, prop, shown, x, value, digits) {
  if (digits !== void 0) {
    const exactFirst = value !== null || hasFiniteDomain(ctx, x);
    if (!exactFirst) return solveNumerically(ctx, prop, shown, x, digits);
    const r = await solve2(ctx, prop, shown, x, value);
    const set = await approximateSet(r.set, digits);
    return { set, proof: { ...r.proof, text: `${x} \u2208 ${show(set)}` } };
  }
  const X = { t: "sym", name: x };
  if (value) {
    const a = await ctx.decide(prop);
    if (a.value !== "True" && a.value !== "False") throw new SolveError(`solve: cannot decide whether ${x} = ${show(value)} is a solution`);
    const set = a.value === "True" ? op("finite", value) : op("finite");
    const why = a.proof ? [a.proof] : [];
    return { set, proof: note(`${x} \u2208 ${show(set)}`, `${x} = ${show(value)} ${a.value === "True" ? "is" : "is not"} a solution`, why) };
  }
  const memberships = [...ctx.kb.facts.values()].filter((f) => f.prop.t === "op" && f.prop.op === "in" && key(f.prop.args[0]) === x);
  const finite = memberships.find((f) => f.prop.args[1].t === "op" && f.prop.args[1].op === "finite");
  if (finite) return solveInFinite(ctx, prop, shown, x, finite);
  let rank = -1;
  for (const f of memberships) {
    const s = f.prop.args[1];
    if (s.t === "set" && s.name in RANK2 && (rank < 0 || RANK2[s.name] < rank)) rank = RANK2[s.name];
    if (s.t === "op" && INTERVAL_OPS2.includes(s.op) && (rank < 0 || RANK2.R < rank)) rank = RANK2.R;
  }
  if (rank < 0) throw new SolveError(`solve: ${x} must belong to a number set (\u2115, \u2124, \u211A, \u211D, \u2102) or to a finite set`);
  return solveInNumbers(ctx, prop, shown, X, rank);
}
function hasFiniteDomain(ctx, x) {
  return [...ctx.kb.facts.values()].some((f) => f.prop.t === "op" && f.prop.op === "in" && key(f.prop.args[0]) === x && f.prop.args[1].t === "op" && f.prop.args[1].op === "finite");
}
async function solveInFinite(ctx, prop, shown, x, fact) {
  const elements = fact.prop.args[1].args;
  const kept = [];
  const steps = [];
  for (const e of elements) {
    const a = await ctx.decide(subst(prop, x, e));
    if (a.value !== "True" && a.value !== "False") throw new SolveError(`solve: cannot decide whether ${x} = ${show(e)} is a solution`);
    if (a.value === "True") kept.push(e);
    const tested = subst(shown, x, e);
    steps.push(note(`${x} = ${show(e)}: ${show(tested)} is ${a.value === "True" ? "true" : "false"}`, a.proof ? a.proof.label : "Exact computation"));
  }
  const set = op("finite", ...kept);
  const domain = fact.prop.args[1];
  return { set, proof: note(`${x} \u2208 ${show(set)}`, `Solutions in ${show(domain)}, each element tested`, [fact.proof, ...steps]) };
}
async function solveInNumbers(ctx, prop, shown, X, rank) {
  const x = X.name;
  const S = SYMBOL2[NAMES2[rank]];
  const written = prop.t === "op" && prop.op === "not" && prop.args[0].t === "op" && prop.args[0].op === "eq" ? op("neq", ...prop.args[0].args) : prop;
  const KINDS = { eq: "eq", neq: "ne", gt: "pos", ge: "nonneg", lt: "neg", le: "nonpos" };
  if (written.t !== "op" || !(written.op in KINDS) || written.args.length !== 2) {
    throw new SolveError("solve: an equation or an inequality is expected (=, \u2260, <, \u2264, >, \u2265)");
  }
  const kind = KINDS[written.op];
  const P = op("sub", written.args[0], written.args[1]);
  void canonical;
  if (!isPolynomial(P)) throw new SolveError(`solve: only polynomial equations and inequalities are solved for now`);
  const params = [...symbolsOf(P)].filter((s) => s !== x);
  if (kind !== "eq" && kind !== "ne" && rank === RANK2.C) throw new SolveError(`solve: an inequality needs ${x} \u2208 \u211D (there is no order on \u2102)`);
  if (params.length && (kind !== "eq" || rank < RANK2.R)) {
    throw new SolveError(`solve: with other objects (${params.join(", ")}), only equations in \u211D or \u2102 are solved for now`);
  }
  const poly = await polynomialIn(P, x);
  if (!poly) throw new SolveError("solve: Giac could not expand the polynomial");
  if (params.length && poly.degree > 1) throw new SolveError(`solve: with other objects (${params.join(", ")}), only equations of degree 1 in ${x} are solved for now`);
  const relText = { eq: "=", ne: "\u2260", pos: ">", nonneg: "\u2265", neg: "<", nonpos: "\u2264" };
  const steps = [];
  const writtenAsP = shown.t === "op" && shown.args.length === 2 && key(shown.args[1]) === "0" && key(fold(shown.args[0])) === key(poly.expanded);
  if (!writtenAsP) steps.push(note(`${show(shown)} \u21D4 ${show(poly.expanded)} ${relText[kind]} 0`, "Rearranged: everything on one side"));
  let roots = [];
  if (poly.degree > 0) {
    const found = await exactRoots(P, x);
    if (!found) throw new SolveError(`solve: Giac finds no exact solution; nsolve gives certified decimal values`);
    roots = found;
    steps.push(note(`${show(poly.expanded)} = 0 \u21D4 ${x} \u2208 ${show(op("finite", ...roots))}`, await rootsMethod(poly, roots)));
  } else if (!symbolsOf(poly.expanded).size) {
    steps.push(note(`${show(poly.expanded)} is a constant`, "Exact computation"));
  } else {
    throw new SolveError(`solve: ${x} does not appear in the equation once simplified`);
  }
  const inSet2 = [];
  for (const r of roots) {
    const reason = await outsideOf(r, rank, params.length > 0);
    if (reason && kind === "eq") steps.push(note(`${show(r)} \u2209 ${S}`, reason));
    if (!reason) inSet2.push(r);
  }
  const hyps = [...ctx.kb.facts.values()].filter((f) => {
    const syms = symbolsOf(f.prop);
    if (syms.size !== 1 || !syms.has(x) || f.prop.t === "op" && f.prop.op === "in") return false;
    return f.proof.kind === "hyp" || comparedNumber(f.prop, x) !== null;
  });
  const holds = async (v) => {
    for (const h of hyps) {
      const a = await ctx.decide(subst(h.prop, x, v));
      if (a.value === "False") return h;
    }
    return null;
  };
  if (kind === "eq") {
    const kept = [];
    for (const r of inSet2) {
      const broken = await holds(r);
      if (broken) steps.push(note(`${show(r)} is excluded: ${show(subst(readable(broken.proof.prop), x, r))} is false`, "Hypothesis on " + x, [broken.proof]));
      else kept.push(r);
    }
    const set2 = op("finite", ...await sorted(kept));
    return { set: set2, proof: note(`${x} \u2208 ${show(set2)}`, `Solutions in ${S} of ${show(shown)}`, steps) };
  }
  if (rank === RANK2.C) {
    const C = { t: "set", name: "C" };
    const set2 = inSet2.length ? op("setminus", C, op("finite", ...inSet2)) : C;
    return { set: set2, proof: note(`${x} \u2208 ${show(set2)}`, `Solutions in \u2102 of ${show(shown)}`, steps) };
  }
  const real2 = [];
  for (const r of roots) if (await isRealValue(r)) real2.push(r);
  const bounds = hyps.map((h) => comparedNumber(h.prop, x)).filter((t) => t !== null);
  const rootKeys = new Set(real2.map(key));
  const cuts = await sorted(uniq([...real2, ...bounds]));
  const signAt = async (v) => {
    if (rootKeys.has(key(v))) return 0;
    const value = subst(P, x, v);
    const pos = await ctx.decide(op("lt", ZERO5, value));
    if (pos.value === "True") return 1;
    const zero = await ctx.decide(op("eq", value, ZERO5));
    if (zero.value === "True") return 0;
    if (pos.value === "False" && zero.value === "False") return -1;
    throw new SolveError(`solve: cannot decide the sign for ${x} = ${show(v)}`);
  };
  const wanted = {
    eq: (s) => s === 0,
    ne: (s) => s !== 0,
    pos: (s) => s > 0,
    nonneg: (s) => s >= 0,
    neg: (s) => s < 0,
    nonpos: (s) => s <= 0
  };
  const signs = [];
  const test = async (v, label) => {
    const sign2 = await signAt(v);
    const broken = await holds(v);
    signs.push(`${label}: ${sign2 > 0 ? "+" : sign2 < 0 ? "\u2212" : "0"}${broken ? ` (excluded by ${show(readable(broken.proof.prop))})` : ""}`);
    return wanted[kind](sign2) && !broken;
  };
  const pieces = await signTable(cuts, test);
  steps.push(note(`sign of ${show(poly.expanded)}: ${signs.join(", ")}`, "Sign table: one exact test value per interval"));
  let set = setOfPieces(pieces);
  if (rank < RANK2.R) {
    const inReals = set;
    set = await integersOrRationals(set, pieces, rank);
    if (set.t === "op" && set.op === "finite") {
      steps.push(note(`${show(inReals)} \u2229 ${S} = ${show(set)}`, `The ${rank === RANK2.N ? "natural numbers" : "integers"} of the solutions in \u211D (bounds rounded exactly)`));
    }
  }
  return { set, proof: note(`${x} \u2208 ${show(set)}`, `Solutions in ${S} of ${show(shown)}`, steps) };
}
async function rootsMethod(poly, roots) {
  if (poly.degree === 1) return "Linear equation: a\xB7x + b = 0 \u21D4 x = -b/a";
  if (roots.every((r) => r.t === "num")) {
    const f = await factoredOverQ(poly.expanded);
    if (f) return `Factorization (Giac): ${show(poly.expanded)} = ${show(f)}, then zero product rule: a\xB7b = 0 \u21D4 a = 0 \u2228 b = 0`;
  }
  if (poly.degree === 2 && poly.coefficients.every((t) => t.t === "num")) {
    const [a, b, c] = poly.coefficients;
    const delta = fold(op("sub", op("pow", b, n(2n)), op("mul", n(4n), op("mul", a, c))));
    const sign2 = delta.t === "num" ? delta.p > 0n ? "> 0: two real roots" : delta.p === 0n ? "= 0: one double root" : "< 0: two complex roots" : "";
    return `Quadratic formula: \u0394 = b\xB2 - 4ac = ${show(delta)} ${sign2}, x = (-b \xB1 \u221A\u0394)/(2a)`;
  }
  return "Roots of a polynomial (Giac), each checked by substitution";
}
async function outsideOf(r, rank, parametric) {
  if (parametric || rank === RANK2.C) return null;
  if (!await isRealValue(r)) return "Computer algebra (Giac): not a real number";
  if (rank === RANK2.R) return null;
  if (r.t !== "num") return "Computer algebra (Giac): an irrational number";
  if (rank === RANK2.Q) return null;
  if (r.q !== 1n) return `${show(r)} is not an integer`;
  if (rank === RANK2.N && r.p < 0n) return `${show(r)} is negative`;
  return null;
}
function uniq(ts) {
  const seen = /* @__PURE__ */ new Set();
  return ts.filter((t) => !seen.has(key(t)) && seen.add(key(t)));
}
async function sorted(ts) {
  const withBounds = ts.map((t) => ({ t, b: enclose(t) }));
  if (withBounds.some((w) => !w.b)) return ts;
  const mid = (w) => Number(w.b.lo.p) / Number(w.b.lo.q);
  return withBounds.sort((u, v) => mid(u) - mid(v)).map((w) => w.t);
}
function comparedNumber(t, x) {
  const p = t.t === "op" && t.op === "not" ? t.args[0] : t;
  if (p.t !== "op" || !["lt", "le", "gt", "ge", "eq"].includes(p.op)) return null;
  const [a, b] = p.args;
  if (a.t === "sym" && a.name === x && b.t === "num") return b;
  if (b.t === "sym" && b.name === x && a.t === "num") return a;
  return null;
}
async function signTable(cuts, test) {
  const pieces = [];
  const bounds = cuts.map((c) => enclose(c));
  if (bounds.some((b) => !b)) throw new SolveError("solve: the roots could not be ordered");
  const q3 = (b) => n(b.p, b.q);
  const half = (a, b) => n(a.p * b.q + b.p * a.q, 2n * a.q * b.q);
  for (let i = 0; i <= cuts.length; i++) {
    const lo = i === 0 ? MINUS_INF : cuts[i - 1];
    const hi = i === cuts.length ? INF2 : cuts[i];
    const value = !cuts.length ? ZERO5 : i === 0 ? n(floor(bounds[0].lo) - 1n) : i === cuts.length ? n(ceil(bounds[i - 1].hi) + 1n) : half(bounds[i - 1].hi, bounds[i].lo);
    void q3;
    const text = `]${show(lo)}, ${show(hi)}[`;
    pieces.push({ lo, hi, point: false, included: await test(value, text), text });
    if (i < cuts.length) pieces.push({ lo: cuts[i], hi: cuts[i], point: true, included: await test(cuts[i], show(cuts[i])), text: show(cuts[i]) });
  }
  return pieces;
}
var floor = (a) => a.p >= 0n ? a.p / a.q : -((-a.p + a.q - 1n) / a.q);
var ceil = (a) => -floor({ p: -a.p, q: a.q });
function setOfPieces(pieces) {
  const parts = [];
  const points = [];
  let i = 0;
  while (i < pieces.length) {
    if (!pieces[i].included) {
      i++;
      continue;
    }
    let j = i;
    while (j + 1 < pieces.length && pieces[j + 1].included) j++;
    const first = pieces[i];
    const last = pieces[j];
    if (i === j && first.point) points.push(first.lo);
    else {
      const loClosed = first.point;
      const hiClosed = last.point;
      const lo = first.lo;
      const hi = last.hi;
      if (lo === MINUS_INF && hi === INF2) return { t: "set", name: "R" };
      parts.push(op((loClosed ? "ic" : "io") + (hiClosed ? "c" : "o"), lo, hi));
    }
    i = j + 1;
  }
  const excluded = pieces.filter((p) => p.point && !p.included).map((p) => p.lo);
  if (pieces.every((p) => p.included || p.point) && !points.length) return excluded.length ? op("setminus", { t: "set", name: "R" }, op("finite", ...excluded)) : { t: "set", name: "R" };
  const all = [...parts, ...points.length ? [op("finite", ...points)] : []];
  if (!all.length) return op("finite");
  return all.reduce((u, p) => op("union", u, p));
}
async function integersOrRationals(set, pieces, rank) {
  const S = { t: "set", name: NAMES2[rank] };
  if (rank === RANK2.Q) return op("inter", S, set);
  const unbounded = pieces.some((p) => p.included && !p.point && (p.lo === MINUS_INF || p.hi === INF2));
  if (unbounded) return op("inter", S, set);
  const ints = [];
  for (const p of pieces) {
    if (!p.included) continue;
    if (p.point) {
      if (p.lo.t === "num" && p.lo.q === 1n) ints.push(p.lo.p);
      continue;
    }
    const lo = await roundExact(p.lo, "floor", 0);
    const hi = await roundExact(p.hi, "ceil", 0);
    for (let k = lo.p + 1n; k < hi.p; k++) ints.push(k);
  }
  const kept = [...new Set(ints)].filter((k) => rank !== RANK2.N || k >= 0n).sort((a, b) => a < b ? -1 : 1);
  return op("finite", ...kept.map((k) => n(k)));
}
var toQ = (t) => t.t === "num" ? { p: t.p, q: t.q } : null;
var fromQ = (x, places) => ({ ...n(x.p, x.q), ...places === void 0 ? {} : { decimals: places } });
var lt = (a, b) => a.p * b.q < b.p * a.q;
async function solveNumerically(ctx, prop, shown, x, digits) {
  const memberships = [...ctx.kb.facts.values()].filter((f) => f.prop.t === "op" && f.prop.op === "in" && key(f.prop.args[0]) === x);
  let rank = -1;
  for (const f of memberships) {
    const set2 = f.prop.args[1];
    if (set2.t === "set" && set2.name in RANK2 && (rank < 0 || RANK2[set2.name] < rank)) rank = RANK2[set2.name];
    if (set2.t === "op" && INTERVAL_OPS2.includes(set2.op) && (rank < 0 || RANK2.R < rank)) rank = RANK2.R;
  }
  if (rank < 0) throw new SolveError(`nsolve: ${x} must belong to a number set (\u2115, \u2124, \u211A, \u211D) or to a finite set`);
  if (rank === RANK2.C) throw new SolveError("nsolve: only real solutions are computed for now (\u2115, \u2124, \u211A, \u211D)");
  const S = SYMBOL2[NAMES2[rank]];
  const written = prop.t === "op" && prop.op === "not" && prop.args[0].t === "op" && prop.args[0].op === "eq" ? op("neq", ...prop.args[0].args) : prop;
  const KINDS = { eq: "eq", neq: "ne", gt: "pos", ge: "nonneg", lt: "neg", le: "nonpos" };
  if (written.t !== "op" || !(written.op in KINDS) || written.args.length !== 2) {
    throw new SolveError("nsolve: an equation or an inequality is expected (=, \u2260, <, \u2264, >, \u2265)");
  }
  const kind = KINDS[written.op];
  const P = op("sub", written.args[0], written.args[1]);
  if (!isPolynomial(P)) throw new SolveError("nsolve: only polynomial equations and inequalities are solved for now");
  const others = [...symbolsOf(P)].filter((s) => s !== x);
  if (others.length) throw new SolveError(`nsolve: the polynomial must have numbers as coefficients (${others.join(", ")} has no value)`);
  const poly = await polynomialIn(P, x);
  if (!poly) throw new SolveError("nsolve: Giac could not expand the polynomial");
  const coefficients = poly.coefficients.map(toQ);
  if (coefficients.some((c) => !c)) throw new SolveError("nsolve: the coefficients must be rational numbers");
  if (poly.degree < 1) throw new SolveError(`nsolve: ${x} does not appear once simplified; solve gives the answer`);
  const rr = realRoots(coefficients);
  const steps = [];
  const relText = { eq: "=", ne: "\u2260", pos: ">", nonneg: "\u2265", neg: "<", nonpos: "\u2264" };
  const writtenAsP = shown.t === "op" && shown.args.length === 2 && key(shown.args[1]) === "0" && key(fold(shown.args[0])) === key(poly.expanded);
  if (!writtenAsP) steps.push(note(`${show(shown)} \u21D4 ${show(poly.expanded)} ${relText[kind]} 0`, "Rearranged: everything on one side"));
  steps.push(note(`${show(poly.expanded)} has ${rr.count} distinct real root${rr.count === 1 ? "" : "s"}`, "Sturm's theorem, in exact rational arithmetic"));
  const hyps = [...ctx.kb.facts.values()].filter((f) => {
    const syms = symbolsOf(f.prop);
    return syms.size === 1 && syms.has(x) && comparedNumber(f.prop, x) !== null;
  });
  const cutsQ = uniq(hyps.map((h) => comparedNumber(h.prop, x))).map(toQ).filter((c) => c !== null);
  for (const r of rr.roots) for (const c of cutsQ) rr.separate(r, c);
  const inside = (r) => r.exact ?? { ...q22(r.lo, r.hi) };
  const holdsAt = async (v) => {
    for (const h of hyps) {
      const a = await ctx.decide(subst(h.prop, x, fromQ(v)));
      if (a.value === "False") return h;
    }
    return null;
  };
  const rounded = /* @__PURE__ */ new Map();
  for (const r of rr.roots) {
    const v = rr.round(r, digits);
    if (!v) throw new SolveError(`nsolve: a root could not be rounded to ${digits} digits with certainty; try fewer digits`);
    rounded.set(r, fromQ(v.value, v.places));
  }
  const rootNote = (r) => note(
    `a root, rounded to ${show(rounded.get(r))}`,
    r.exact ? "Exact root, found by the computation" : `Sturm's theorem: exactly one root in an interval whose two ends round to ${show(rounded.get(r))}`
  );
  if (kind === "eq") {
    const kept = [];
    for (const r of rr.roots) {
      steps.push(rootNote(r));
      const value = rounded.get(r);
      if (rank < RANK2.R) {
        const e = r.exact;
        const ok = e && (rank === RANK2.Q || e.q === 1n && (rank !== RANK2.N || e.p >= 0n));
        if (!ok) {
          steps.push(note(`${show(value)}\u2026 \u2209 ${S}`, e ? `${show(fromQ(e))} is not ${rank === RANK2.N ? "a natural number" : "an integer"}` : `Not a rational number: no rational value of ${x} cancels the polynomial in this interval`));
          continue;
        }
      }
      const broken = await holdsAt(inside(r));
      if (broken) steps.push(note(`${show(value)} is excluded: ${show(readable(broken.proof.prop))} is false there`, "Hypothesis on " + x, [broken.proof]));
      else kept.push(r.exact && rank < RANK2.R ? fromQ(r.exact) : value);
    }
    const set2 = op("finite", ...kept);
    return { set: set2, proof: note(`${x} \u2208 ${show(set2)}`, `Approximate solutions in ${S} of ${show(shown)}, ${digits} significant digit${digits === 1 ? "" : "s"}`, steps) };
  }
  for (const r of rr.roots) steps.push(rootNote(r));
  const cuts = [];
  for (const r of rr.roots) cuts.push({ root: r, c: inside(r), left: r.exact ?? r.lo, right: r.exact ?? r.hi, shown: rounded.get(r) });
  for (const c of cutsQ) {
    if (rr.roots.some((r) => r.exact && r.exact.p === c.p && r.exact.q === c.q)) continue;
    cuts.push({ root: null, c, left: c, right: c, shown: fromQ(c) });
  }
  cuts.sort((u, v) => lt(u.left, v.left) ? -1 : 1);
  const wanted = {
    eq: (s) => s === 0,
    ne: (s) => s !== 0,
    pos: (s) => s > 0,
    nonneg: (s) => s >= 0,
    neg: (s) => s < 0,
    nonpos: (s) => s <= 0
  };
  const signs = [];
  const pieces = [];
  const test = async (t, sign2, label) => {
    const broken = await holdsAt(t);
    signs.push(`${label}: ${sign2 > 0 ? "+" : sign2 < 0 ? "\u2212" : "0"}${broken ? ` (excluded by ${show(readable(broken.proof.prop))})` : ""}`);
    return wanted[kind](sign2) && !broken;
  };
  for (let i = 0; i <= cuts.length; i++) {
    const lo = i === 0 ? MINUS_INF : cuts[i - 1].shown;
    const hi = i === cuts.length ? INF2 : cuts[i].shown;
    const t = !cuts.length ? q22(ZQ, ZQ) : i === 0 ? { p: cuts[0].left.p - cuts[0].left.q, q: cuts[0].left.q } : i === cuts.length ? { p: cuts[i - 1].right.p + cuts[i - 1].right.q, q: cuts[i - 1].right.q } : lt(cuts[i - 1].right, cuts[i].left) ? q22(cuts[i - 1].right, cuts[i].left) : cuts[i - 1].right;
    const text = `]${show(lo)}, ${show(hi)}[`;
    pieces.push({ lo, hi, point: false, included: await test(t, rr.signAt(t), text), text });
    if (i < cuts.length) {
      const cut = cuts[i];
      const sign2 = cut.root ? 0 : rr.signAt(cut.c);
      pieces.push({ lo: cut.shown, hi: cut.shown, point: true, included: await test(cut.c, sign2, show(cut.shown)), text: show(cut.shown) });
    }
  }
  steps.push(note(`sign of ${show(poly.expanded)}: ${signs.join(", ")}`, "Sign table: one exact test value per interval"));
  let set = setOfPieces(pieces);
  if (rank < RANK2.R) {
    const Sset = { t: "set", name: NAMES2[rank] };
    const unbounded = pieces.some((p) => p.included && !p.point && (p.lo === MINUS_INF || p.hi === INF2));
    if (unbounded || rank === RANK2.Q) set = op("inter", Sset, set);
    else {
      const lo = cuts[0].left;
      const hi = cuts[cuts.length - 1].right;
      const from = lo.p / lo.q - 1n;
      const to = hi.p / hi.q + 1n;
      if (to - from > 10000n) throw new SolveError("nsolve: too many integer solutions to list");
      const ints = [];
      for (let k = from; k <= to; k++) {
        if (rank === RANK2.N && k < 0n) continue;
        if (wanted[kind](rr.signAt({ p: k, q: 1n })) && !await holdsAt({ p: k, q: 1n })) ints.push(n(k));
      }
      set = op("finite", ...ints);
      steps.push(note(`${show(set)}`, `The ${rank === RANK2.N ? "natural numbers" : "integers"} of the solutions in \u211D, each tested exactly`));
    }
  }
  return { set, proof: note(`${x} \u2208 ${show(set)}`, `Approximate solutions in ${S} of ${show(shown)}, ${digits} significant digit${digits === 1 ? "" : "s"}`, steps) };
}
var ZQ = { p: 0n, q: 1n };
function q22(a, b) {
  const p = a.p * b.q + b.p * a.q;
  const d = 2n * a.q * b.q;
  return { p, q: d };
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
      if (!st.title) throw new Error(`Theorem base: ${st.name} needs a name, e.g. Theorem ${st.name} "Name in words": \u2026`);
      this.kb.theorems.push(makeTheorem(st.name, st.title, st.vars, st.body, st.forward, false));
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
        for (const n2 of st.names) this.declare(n2, "generic", null, null);
        this.checkDeclared(st.set);
        const set = this.resolveOperators(st.set);
        for (const n2 of st.names) await this.hypothesis(op(st.rel, sym(n2), set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          await this.hypothesis(st.cond);
        }
        return `Let ${st.names.join(", ")} ${{ in: "\u2208", subseteq: "\u2286", subsetneq: "\u228A" }[st.rel]} ${show(set)}${st.cond ? ` such that ${show(st.cond)}` : ""}`;
      }
      case "let-sort":
        this.declare(st.name, "generic", st.sort, null);
        return `Let ${st.name} : ${st.sort}`;
      case "let-def": {
        this.checkDeclared(st.value);
        let value = this.resolveOperators(st.value);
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
        this.kb.theorems.push(makeTheorem(st.name, st.title ?? st.name, st.vars, st.body, st.forward, true));
        return `Theorem ${st.name}${st.title ? ` "${st.title}"` : ""} admitted (not proved).`;
      case "unset":
        return this.unset(st.name);
      case "query": {
        const a = await this.decide(st.prop);
        return formatAnswer(a);
      }
      case "why": {
        const a = await this.decide(st.prop);
        const asProved = canonical(await this.resolveRounding(this.expandDefinitions(st.prop)));
        const written = this.resolveOperators(st.prop);
        if (a.proof && key(a.proof.prop) === key(asProved)) a.proof = { ...a.proof, prop: written };
        if (a.value === "False" && a.proof) a.proof = { ...a.proof, prop: negationOf(written), text: void 0 };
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
        if (this.isSet(value)) return show(finiteSet(value) ?? await this.simplifyElements(value));
        return value.t === "num" ? show(value) : evaluate(value);
      }
      case "solve": {
        this.checkDeclared(st.prop);
        const { set, proof } = await this.solutions(st.prop, st.unknown);
        const [first, ...rest] = renderProof(proof).split("\n");
        const approx = await approximationOf(set);
        return [first, ...approx ? [`    ${approx}`] : [], ...rest].join("\n");
      }
      case "nsolve": {
        this.checkDeclared(st.prop);
        const digits = st.digits ? this.positiveInteger(st.digits, "nsolve: number of significant digits", 1) : 10;
        return renderProof((await this.solutions(st.prop, st.unknown, false, digits)).proof);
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
    for (const n2 of symbolsOf(t)) {
      if (!this.kb.symbols.has(n2)) throw new S4MError(`${n2} is not declared`);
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
    if (["add", "mul", "div", "pow", "neg"].includes(t.op) && args.some((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} is an arithmetic operation on a set (\u222A, \u2229 and \u2216 are the operations on sets)`);
    }
    if (["union", "inter", "setminus"].includes(t.op) && !args.every((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} needs two sets`);
    }
    return { t: "op", op: t.op, args };
  }
  /** The elements of the finite sets in a set expression, simplified (by Giac when they are not plain numbers). */
  async simplifyElements(t) {
    if (t.t !== "op") return t;
    if (t.op === "finite") {
      const items = [];
      for (const e of t.args) {
        const v = e.t === "num" ? e : fold(e);
        if (v.t === "num" || isAlgebraicForm(v) && hasDecimals(v) || symbolsOf(v).size || this.isSet(v)) items.push(v);
        else {
          const st = parseStatement(await evaluate(v));
          items.push(st.kind === "eval" ? st.expr : v);
        }
      }
      return op("finite", ...items);
    }
    return { t: "op", op: t.op, args: await Promise.all(t.args.map((a) => this.simplifyElements(a))) };
  }
  /** Whether a term denotes a set: a set construct, or an object declared as one. */
  isSet(t) {
    if (t.t === "set") return true;
    if (t.t === "op") return ["icc", "ioo", "ico", "ioc", "finite", "Pow", "FA", "Fun", "setminus", "union", "inter", "solve", "nsolve"].includes(t.op);
    if (t.t !== "sym") return false;
    const info = this.kb.symbols.get(t.name);
    if (info?.sort === "Set") return true;
    if (info?.kind === "defined" && info.value) return this.isSet(info.value);
    return this.kb.hyps.some((h) => h.prop.t === "op" && h.prop.op === "in" && h.prop.args[0].t === "sym" && h.prop.args[0].name === t.name && h.prop.args[1].t === "op" && h.prop.args[1].op === "Pow") || this.kb.hyps.some((h) => h.prop.t === "op" && (h.prop.op === "subseteq" || h.prop.op === "subsetneq") && h.prop.args[0].t === "sym" && h.prop.args[0].name === t.name);
  }
  /**
   * Primitive functions are maps with a domain: evaluating outside it is an
   * error, and so is not being able to prove that the argument is inside.
   */
  async checkDomains(t) {
    if (t.t !== "op") return;
    if (t.op === "solve" || t.op === "nsolve") return;
    for (const a2 of t.args) await this.checkDomains(a2);
    const [a, b] = t.args;
    if (t.op === "fn:sqrt") {
      await this.require(op("le", num(0n), a), `\u221A needs ${show(a)} \u2265 0`, async () => isGround(a) && a.t === "num" ? ` In \u2102, the numbers whose square is ${show(a)} are ${await complexSquareRoots(a)}.` : "");
    }
    if (t.op === "fn:ln") await this.require(op("lt", num(0n), a), `ln needs ${show(a)} > 0`);
    if (t.op === "fn:approx" && !this.isSet(a)) {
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
    if (node.t === "op" && node.op === "fn:approx" && this.isSet(args[0])) {
      try {
        return await approximateSet(args[0], this.positiveInteger(args[1], "approx: number of significant digits", 1));
      } catch {
        throw new S4MError(`approx: the elements and bounds of ${show(args[0])} must be real numbers with a value`);
      }
    }
    if (node.t === "op" && node.op === "fn:approx" && symbolsOf(args[0]).size === 0) {
      const value = await approximateNumber(args[0], this.positiveInteger(args[1], "approx: number of significant digits", 1));
      return value.t === "num" ? fold({ t: "num", p: value.p, q: value.q }) : value;
    }
    if (node.t === "op" && node.op === "solve") {
      const unknown = args[1]?.t === "sym" ? args[1].name : null;
      return (await this.solutions(t.args[0], unknown, true)).set;
    }
    if (node.t === "op" && node.op === "nsolve") {
      const unknown = args[2]?.t === "sym" ? args[2].name : null;
      const digits = this.positiveInteger(args[1], "nsolve: number of significant digits", 1);
      return (await this.solutions(t.args[0], unknown, true, digits)).set;
    }
    if (isRounding(node) && symbolsOf(args[0]).size === 0) {
      const kind = node.op.slice(3);
      const value = await roundNumber(args[0], kind, this.places(args[1], kind));
      return value.t === "num" ? fold({ t: "num", p: value.p, q: value.q }) : value;
    }
    return node;
  }
  /**
   * The decimal form of a computed rounding at top level: round(√2, 3) → 1.414,
   * approx(π) → 3.141592654 (trailing zeros dropped). Undefined otherwise.
   */
  async decimalText(e, value) {
    if (e.t !== "op") return void 0;
    if (value.t !== "num") return (e.op === "fn:approx" || isRounding(e)) && isAlgebraicForm(value) ? show(value) : void 0;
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
    let a = decideProp(this.kb, prop);
    if (a.value === "Unknown") a = await this.decideByFactoring(prop) ?? a;
    if (a.value === "True") return;
    const extra = a.value === "False" && hint ? await hint() : "";
    throw new S4MError(a.value === "False" ? `${need}, which is false.${extra}` : `${need}, which is not proved.`);
  }
  async hypothesis(prop) {
    const e = this.expandDefinitions(prop);
    const p = containsRounding(e) ? await this.resolveRounding(e) : e;
    this.kb.hyps.push({ prop: p, at: this.at });
    const label = `hypothesis, ${formatRefs(this.kb.refStyle, [this.at])}`;
    const proof = { prop: p, kind: "hyp", label, children: this.definitionsUsed(prop), at: this.at };
    assertFact(this.kb, p, proof);
    const parts = (t) => t.t === "op" && t.op === "and" ? t.args.flatMap(parts) : [t];
    for (const part of parts(p)) {
      await this.factorHypothesis(part, { ...proof, prop: part });
      await this.solveHypothesis(part, { ...proof, prop: part });
      await this.separateHypothesis(part);
    }
  }
  /**
   * A polynomial relation on several objects: for each object x whose terms are
   * apart from the others' (x² + y² < 1, not x·y < 1), the relation on x alone
   * that follows from it (x² < 1, as y² ≥ 0) is decided; if true, it is added
   * as a fact and solved like a hypothesis on one object (x ∈ ]-1, 1[).
   */
  async separateHypothesis(p) {
    if (p.t !== "op" || !["eq", "lt", "le", "gt", "ge"].includes(p.op)) return;
    const objects = [...symbolsOf(p)];
    if (objects.length < 2 || objects.some((o) => this.kb.symbols.get(o)?.kind !== "generic")) return;
    const d = op("sub", p.args[0], p.args[1]);
    if (!isPolynomial(d)) return;
    const expanded = await expandPolynomial(d);
    if (!expanded) return;
    const terms = [];
    const walk2 = (t, negative) => {
      if (t.t === "op" && (t.op === "add" || t.op === "sub")) {
        walk2(t.args[0], negative);
        walk2(t.args[1], t.op === "sub" ? !negative : negative);
      } else if (t.t === "op" && t.op === "neg") walk2(t.args[0], !negative);
      else terms.push(negative ? op("neg", t) : t);
    };
    walk2(expanded, false);
    const sum = (ts) => ts.reduce((a, b) => b.t === "op" && b.op === "neg" ? op("sub", a, b.args[0]) : op("add", a, b));
    for (const x of objects) {
      const own = terms.filter((t) => symbolsOf(t).has(x));
      if (own.some((t) => symbolsOf(t).size > 1)) continue;
      const constant2 = terms.filter((t) => symbolsOf(t).size === 0);
      const right = constant2.length ? fold(op("neg", sum(constant2))) : num(0n);
      const left = sum(own);
      const candidates = p.op === "eq" ? [op("le", left, right), op("ge", left, right)] : [op(p.op, left, right)];
      for (const q3 of candidates) {
        const a = await this.decideExpanded(q3);
        if (a.value !== "True" || !a.proof) continue;
        try {
          assertFact(this.kb, q3, { ...a.proof, prop: q3 });
        } catch {
          continue;
        }
        await this.solveHypothesis(q3, { ...a.proof, prop: q3 });
      }
    }
  }
  /**
   * A non-linear polynomial equation or inequality on one object, as a
   * hypothesis: its solutions are added as a fact, for reasoning by cases.
   * x² = 1 gives x ∈ {-1, 1}; z² > 4 gives z ∈ ]-∞, -2[ ∪ ]2, +∞[.
   */
  async solveHypothesis(p, proof) {
    if (p.t !== "op" || !["eq", "lt", "le", "gt", "ge"].includes(p.op)) return;
    const objects = [...symbolsOf(p)];
    if (objects.length !== 1 || this.kb.symbols.get(objects[0])?.kind !== "generic") return;
    const d = op("sub", p.args[0], p.args[1]);
    if (!isPolynomial(d) || !await this.nonLinear(d)) return;
    let found;
    try {
      found = await this.solutions(p, objects[0], true);
    } catch {
      return;
    }
    const fact = op("in", sym(objects[0]), found.set);
    const children = [proof, ...found.proof.children.filter((c) => !c.label.startsWith("Rearranged"))];
    try {
      assertFact(this.kb, fact, { prop: fact, kind: "decider", label: found.proof.label ?? "Solutions", children });
    } catch {
    }
  }
  /** Whether a polynomial has a degree of at least 2 (x² - 1, x·y); a linear one needs no solving. */
  async nonLinear(d) {
    const has = (t) => t.t === "op" && (t.op === "pow" || t.op === "mul" && t.args.filter((a) => symbolsOf(a).size > 0).length > 1 || t.args.some(has));
    return has(d);
  }
  /**
   * solve: the unknown is the only object of the proposition, or the one named
   * after "for"; it must be declared. `expanded`: the proposition already has its
   * definitions replaced (solve(…) used as a value).
   */
  async solutions(prop, unknown, expanded = false, digits) {
    const objects = [...symbolsOf(prop)];
    const x = unknown ?? (objects.length === 1 ? objects[0] : null);
    if (!x) {
      throw new S4MError(objects.length ? `solve: several objects (${objects.join(", ")}): say which one is the unknown, e.g. solve \u2026 for ${objects[0]}` : "solve: the equation has no unknown");
    }
    const info = this.kb.symbols.get(x);
    if (!info) throw new S4MError(`${x} is not declared`);
    const value = info.kind === "defined" && info.value ? this.expandDefinitions(info.value) : null;
    const p = expanded ? prop : this.expandDefinitions(prop);
    try {
      return await solve2({ kb: this.kb, decide: (q3) => this.decideExpanded(q3) }, p, prop, x, value, digits);
    } catch (e) {
      if (e instanceof SolveError) throw new S4MError(e.message);
      throw e;
    }
  }
  async decide(prop) {
    this.checkDeclared(prop);
    const answer = await this.decideExpanded(this.expandDefinitions(prop));
    return this.withDefinitions(answer, prop);
  }
  /** Decides a proposition whose definitions are already replaced: every step, Giac included. */
  async decideExpanded(e) {
    let p = e;
    await this.checkDomains(p);
    p = await this.resolveRounding(p);
    let answer = decideProp(this.kb, p);
    if (answer.value === "Unknown") answer = await this.decideByAlgebra(p) ?? answer;
    if (answer.value === "Unknown") answer = await this.decideByFactoring(p) ?? answer;
    return answer;
  }
  /** The question was decided on a := 42 replaced by 42: the definition is part of the proof. */
  withDefinitions(decided, prop) {
    let answer = decided;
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
        const text = s.shownAs ? `${name} = ${s.shownAs}` : void 0;
        proofs.push({ prop, kind: "hyp", label: `definition, ${formatRefs(this.kb.refStyle, [s.at])}`, children: [], at: s.at, text });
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
    const proof = { prop: eq, kind: "decider", label: "Computer algebra (Giac): the difference simplifies to 0", children: [] };
    return { value: negated ? "False" : "True", proof };
  }
  /**
   * A polynomial relation decided on its factored form: x² - 1 ≠ 0 becomes
   * (x - 1)·(x + 1) ≠ 0, which the sign rules settle from x ≠ 1 and x ≠ -1.
   * Giac factors (over ℚ, then over ℝ), and the factorization is checked
   * (the difference simplifies to 0) before it is used. Here, between two
   * statements, Giac can be called; the proof search itself never calls it.
   */
  /**
   * The factored form of a polynomial with objects, checked (the difference
   * simplifies to 0); null if it is not a product once factored.
   * Over ℚ for any number of objects; over ℝ (by the roots) for one object only.
   */
  async factored(d) {
    const objects = symbolsOf(d).size;
    if (!objects || !isPolynomial(d) || isProduct(d)) return null;
    for (const field of objects === 1 ? ["Q", "R"] : ["Q"]) {
      try {
        const st = parseStatement(await factorOver(d, field));
        if (st.kind === "eval" && isProduct(st.expr)) return await differenceIsZero(d, st.expr) ? st.expr : null;
      } catch {
        return null;
      }
    }
    return null;
  }
  /**
   * A hypothesis P ≠ 0 or P = 0, P a polynomial: its factored form is added as
   * a fact, so that the zero product rule gives the factors (x² - 1 ≠ 0 gives
   * x - 1 ≠ 0 and x + 1 ≠ 0). Giac is called here, once, between statements.
   */
  async factorHypothesis(p, proof) {
    const c = canonical(p);
    const negated = c.t === "op" && c.op === "not";
    const rel2 = negated ? c.args[0] : c;
    if (rel2.t !== "op" || rel2.op !== "eq") return;
    const [l, r] = rel2.args;
    const isZero2 = (t) => t.t === "num" && t.p === 0n;
    const d = isZero2(r) ? l : isZero2(l) ? r : op("sub", l, r);
    const factored = await this.factored(d);
    if (!factored) return;
    const eq = op("eq", factored, num(0n));
    const fact = negated ? op("not", eq) : eq;
    assertFact(this.kb, fact, { prop: fact, kind: "decider", label: `Factorization (Giac): ${show(d)} = ${show(factored)}`, children: [proof] });
  }
  async decideByFactoring(p) {
    const c = canonical(p);
    if (c.t !== "op") return null;
    const negated = c.op === "not";
    const rel2 = negated ? c.args[0] : c;
    if (rel2.t !== "op" || !["eq", "lt", "le"].includes(rel2.op)) return null;
    const [l, r] = rel2.args;
    const zero = num(0n);
    const isZero2 = (t) => t.t === "num" && t.p === 0n;
    const leftOfZero = rel2.op !== "eq" && isZero2(r);
    const d = isZero2(r) ? l : isZero2(l) ? r : rel2.op === "eq" ? op("sub", l, r) : op("sub", r, l);
    const factored = await this.factored(d);
    if (!factored) return null;
    const goalRel = rel2.op === "eq" ? op("eq", factored, zero) : leftOfZero ? op(rel2.op, factored, zero) : op(rel2.op, zero, factored);
    const goal = negated ? op("not", goalRel) : goalRel;
    const a = decideProp(this.kb, goal);
    if (a.value !== "True" && a.value !== "False") return null;
    if (!a.proof) return null;
    const child = { ...a.proof, prop: a.value === "False" ? negationOf(goal) : goal };
    const proof = { prop: p, kind: "decider", label: `Factorization (Giac): ${show(d)} = ${show(factored)}`, children: [child] };
    return { value: a.value, proof };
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
    for (const n2 of removed) this.kb.symbols.delete(n2);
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
  return t.op === "solve" || t.op === "nsolve" || t.args.some(containsRounding) || isRounding(t);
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
    return `${a.value}, by contradiction: assuming it leads to ${show(readable2(c.fact.prop))}, which ${c.reason}.
${renderProof(c.fact.proof)}`;
  }
  if (a.value === "Independent") return `${formatAnswer(a)}
The hypotheses do not settle it.`;
  return `${a.value}
No proof or refutation found with the available theorems.`;
}
function explainContradiction(c) {
  const stated = c.fact.proof.kind === "hyp" ? c.fact.proof.prop : readable2(c.fact.prop);
  const message = `Contradiction: ${show(stated)} ${c.reason}. Nothing was added to the context.`;
  const bare = c.fact.proof.kind === "hyp" && !c.fact.proof.children.length;
  if (!bare) return `${message}
${renderProof(c.fact.proof)}`;
  return c.other && (c.other.kind !== "hyp" || c.other.children.length) ? `${message}
${renderProof(c.other)}` : message;
}
var KIND_LABEL = {
  hyp: (p) => p.label,
  // A base theorem by its statement; a theorem of the user by its name, which they chose.
  thm: (p) => p.rule ?? p.label,
  admitted: (p) => p.rule ?? `${p.label} (admitted)`,
  decider: (p) => p.label,
  absurd: (p) => p.label
};
function readable2(t) {
  if (t.t === "op" && (t.op === "lt" || t.op === "le") && t.args[0].t === "num" && t.args[1].t !== "num") {
    return op(t.op === "lt" ? "gt" : "ge", t.args[1], t.args[0]);
  }
  return t;
}
function renderProof(proof) {
  const lines = [];
  const shown = /* @__PURE__ */ new Set();
  const walk2 = (p, prefix, last, root) => {
    const head = root ? "" : `${prefix}${last ? "\u2514\u2500 " : "\u251C\u2500 "}`;
    const text = p.text ?? show(p.kind === "hyp" ? p.prop : readable2(p.prop));
    const children = p.children;
    const id = `${p.text ?? key(p.prop)}|${KIND_LABEL[p.kind](p)}`;
    if (children.length && shown.has(id)) {
      lines.push(`${head}${text}   [shown above]`);
      return;
    }
    shown.add(id);
    lines.push(`${head}${text}   [${KIND_LABEL[p.kind](p)}]`);
    const childPrefix = root ? "" : prefix + (last ? "   " : "\u2502  ");
    const isCase = p.text?.startsWith("case ") ?? false;
    const before = isCase ? new Set(shown) : null;
    children.forEach((c, i) => walk2(c, childPrefix, i === children.length - 1, false));
    if (before) {
      shown.clear();
      before.forEach((s) => shown.add(s));
    }
  };
  walk2(proof, "", true, true);
  return lines.join("\n");
}
function isProduct(t) {
  if (t.t !== "op") return false;
  if (t.op === "neg") return isProduct(t.args[0]);
  if (t.op === "pow") return t.args[1].t === "num" && t.args[1].p > 1n && symbolsOf(t.args[0]).size > 0;
  if (t.op !== "mul") return false;
  const factors = (u) => u.t === "op" && u.op === "mul" ? u.args.flatMap(factors) : [u];
  const nonConstant = factors(t).filter((f) => symbolsOf(f).size > 0);
  return nonConstant.length >= 2 || nonConstant.some(isProduct);
}
function negationOf(p) {
  if (p.t === "op") {
    const [a, b] = p.args;
    switch (p.op) {
      case "lt":
        return op("ge", a, b);
      case "le":
        return op("gt", a, b);
      case "gt":
        return op("le", a, b);
      case "ge":
        return op("lt", a, b);
      case "not":
        return a;
    }
  }
  return op("not", p);
}
function hasDecimals(t) {
  return t.t === "num" ? t.decimals !== void 0 : t.t === "op" && t.args.some(hasDecimals);
}
function isAlgebraicForm(t) {
  const only = (u) => u.t === "num" || u.t === "op" && (u.op === "imag" || ["add", "sub", "mul", "neg"].includes(u.op) && u.args.every(only));
  const hasImag = (u) => u.t === "op" && (u.op === "imag" || u.args.some(hasImag));
  return only(t) && hasImag(t);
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
var base_default = '# Prototype theorem base, written in S4M syntax.\n# "(forward)": cheap rule, applied as soon as a fact arrives.\n\n# Each theorem has an identifier, a name in words and a statement:\n#   Theorem id "Name in words" (forward): \u2200 variables, statement\n# Proofs cite it as "Name in words: statement", the statement exactly as written\n# here: write it as a reader would expect (n \u2265 0 rather than 0 \u2264 n).\n#\n# ----- Sets\nTheorem powerset_member "Elements of a power set" (forward): \u2200 E, S, E \u2208 \u{1D4AB}(S) \u21D2 E \u2286 S\nTheorem member_subset "Elements of a subset" (forward): \u2200 x, E, S, x \u2208 E \u2227 E \u2286 S \u21D2 x \u2208 S\nTheorem subset_trans "Transitivity of inclusion" (forward): \u2200 A, B, C, A \u2286 B \u2227 B \u2286 C \u21D2 A \u2286 C\n\n# ----- Maps\nTheorem image_in_codomain "Image of a map" (forward): \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u21D2 f(A) \u2286 B\nTheorem bounded_image "Bounded image": \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u2227 f(A) is bounded \u21D2 f is bounded\n\n# ----- Topology of \u211D\nTheorem compact_segment "Compactness of a closed segment": \u2200 a, b, a \u2208 \u211D \u2227 b \u2208 \u211D \u2227 a \u2264 b \u21D2 [a, b] is compact\nTheorem continuous_image_compact "Image of a compact set by a continuous map": \u2200 f, A, B, f \u2208 \u{1D4D5}_A(A \u2192 B) \u2227 f is continuous \u2227 A is compact \u21D2 f(A) is compact\nTheorem compact_bounded "Compact sets are bounded": \u2200 S, S \u2286 \u211D \u2227 S is compact \u21D2 S is bounded\n\n# ----- Order of \u211D\n# Transitivity, x < y \u21D2 x \u2264 y, x < y \u21D2 x \u2260 y\u2026 are not theorems: linear arithmetic\n# decides them (src/core/linear.ts). Only facts it cannot compute are stated here,\n# as forward rules so that it can use them.\nTheorem nat_nonneg "Natural numbers are non-negative" (forward): \u2200 n, n \u2208 \u2115 \u21D2 n \u2265 0\nTheorem sq_nonneg "Squares are non-negative" (forward): \u2200 a, a \u2208 \u211D \u21D2 a^2 \u2265 0\n\n# ----- Set operations\nTheorem setminus_left "Set difference, left side" (forward): \u2200 x, A, B, x \u2208 A \u2216 B \u21D2 x \u2208 A\nTheorem setminus_right "Set difference, right side" (forward): \u2200 x, A, B, x \u2208 A \u2216 B \u21D2 x \u2209 B\nTheorem setminus_intro "Membership in a set difference": \u2200 x, A, B, x \u2208 A \u2227 x \u2209 B \u21D2 x \u2208 A \u2216 B\nTheorem inter_left "Intersection, left side" (forward): \u2200 x, A, B, x \u2208 A \u2229 B \u21D2 x \u2208 A\nTheorem inter_right "Intersection, right side" (forward): \u2200 x, A, B, x \u2208 A \u2229 B \u21D2 x \u2208 B\nTheorem inter_intro "Membership in an intersection": \u2200 x, A, B, x \u2208 A \u2227 x \u2208 B \u21D2 x \u2208 A \u2229 B\nTheorem union_left "Union, left side": \u2200 x, A, B, x \u2208 A \u21D2 x \u2208 A \u222A B\nTheorem union_right "Union, right side": \u2200 x, A, B, x \u2208 B \u21D2 x \u2208 A \u222A B\nTheorem strict_subset_trans_left "Transitivity of inclusion, strict on the left": \u2200 A, B, C, A \u228A B \u2227 B \u2286 C \u21D2 A \u228A C\nTheorem strict_subset_trans_right "Transitivity of inclusion, strict on the right": \u2200 A, B, C, A \u2286 B \u2227 B \u228A C \u21D2 A \u228A C\nTheorem setminus_subset "A set difference is a part of the set": \u2200 A, B, A \u2216 B \u2286 A\n';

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
