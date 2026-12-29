// S4M console syntax (proof of concept).
// A line is a statement: a declaration, a hypothesis, a question (a
// proposition) or an expression to evaluate.
// Every construction has a Unicode form and an ASCII alias:
//   ∈ in   ∉ notin   ⊆ subseteq (⊂ subset)   ⊊ subsetneq   ≤ <=   ≥ >=   ≠ !=   ∧ and   ∨ or   ¬ not
//   ⇒ =>   ∀ forall   → ->   ℝ RR   ℕ NN   ℤ ZZ   ℚ QQ   ℂ CC
//   𝒫(E) Pow(E)   𝓕_A(A → B) App(A -> B)   𝓕(A → B) Fun(A -> B)

{{
  const KEYWORDS = new Set([
    'Let', 'Assume', 'Theorem', 'Unset', 'why', 'Why', 'is', 'in', 'notin', 'subset', 'subseteq', 'subsetneq',
    'and', 'or', 'not', 'such', 'that', 'st', 'over', 'forall', 'forward', 'approx', 'pi',
    'sqrt', 'exp', 'ln', 'sin', 'cos', 'tan', 'abs', 'round', 'floor', 'ceil', 'union', 'inter',
    'solve', 'nsolve', 'for', 'oo',
  ]);
  const op = (o, ...args) => ({ t: 'op', op: o, args });
  const fold = (head, tail) => tail.reduce((l, [o, r]) => op(o, l, r), head);
  const ZERO = { t: 'num', p: 0n, q: 1n };
  const INF = op('inf');
  /**
   * S₊ (non-negative), S* (non-zero), S₊* (positive), for S among ℕ ℤ ℚ ℝ ℂ:
   *   ℝ₊ = [0, +∞[, ℝ₊* = ]0, +∞[, ℝ* = ℝ ∖ {0}, ℤ₊ = ℤ ∩ [0, +∞[, ℕ₊ = ℕ…
   * ℂ has no order: ℂ* exists, ℂ₊ does not (null: refused by the caller).
   */
  function signedSet(base, plus, star) {
    if (!plus && !star) return base;
    if (plus && base.name === 'C') return null;
    if (!plus) return op('setminus', base, op('finite', ZERO));
    if (base.name === 'N') return star ? op('setminus', base, op('finite', ZERO)) : base;
    const half = star ? op('ioo', ZERO, INF) : op('ico', ZERO, INF); // [0, +∞[, as one writes it
    return base.name === 'R' ? half : op('inter', base, half);
  }
}}

Line
  = _ s:Statement? _ Comment? _ { return s ?? { kind: 'empty' }; }

Comment = "#" [^\n]*

Statement
  = LetStatement
  / AssumeStatement
  / TheoremStatement
  / UnsetStatement
  / WhyStatement
  / FactorStatement
  / SolveStatement
  / NSolveStatement
  / Query
  / Evaluate

// ------------------------------------------------------------ statements

LetStatement
  // ":=" may be typed with a space (": ="): a colon followed by "=" has no other meaning.
  = "Let" __ name:Ident _ ":" _ "=" _ value:Term
    { return { kind: 'let-def', name, value }; }
  / "Let" __ name:Ident _ ":" _ sort:Ident
    { return { kind: 'let-sort', name, sort }; }
  / "Let" __ names:IdentList _ In _ set:Term cond:(_ SuchThat _ @Prop)?
    { return { kind: 'let-in', names, rel: 'in', set, cond: cond ?? null }; }
  // Let E ⊆ ℝ: a part of a set (Let E ⊊ ℝ: a proper part).
  / "Let" __ names:IdentList _ rel:SubsetOp _ set:Term cond:(_ SuchThat _ @Prop)?
    { return { kind: 'let-in', names, rel, set, cond: cond ?? null }; }

SuchThat = "such" __ "that" !IdentChar / "st" !IdentChar

AssumeStatement
  = "Assume" __ prop:Prop { return { kind: 'assume', prop }; }

// Theorem id "Name in words" (forward): ∀ …, statement. The name is optional.
TheoremStatement
  = "Theorem" __ name:Ident _ title:TheoremTitle? _ fwd:("(" _ "forward" _ ")")? _ ":" _ Forall _ vars:TheoremVars body:Prop
    { return { kind: 'theorem', name, title, forward: fwd !== null, vars, body }; }

TheoremTitle
  = '"' text:$[^"]+ '"' { return text.trim(); }

// "∀ E, S, E ∈ 𝒫(S) ⇒ …": a name is a variable as long as it is not the
// start of the body (i.e. not followed by a relation, "is" or "(").
TheoremVars
  = (@v:Ident !(_ (RelOp / "is" !IdentChar / "(")) _ "," _)+

UnsetStatement
  = "Unset" __ name:Ident { return { kind: 'unset', name }; }

WhyStatement
  = ("why" / "Why") __ prop:Prop _ "?"? { return { kind: 'why', prop }; }

FactorStatement
  = "factor" _ "(" _ expr:Term _ ")" __ "over" __ field:SetConst
    { return { kind: 'factor', expr, field: field.name }; }

// solve P, or solve P for x when P has several objects.
SolveStatement
  = "solve" __ prop:Prop unknown:(__ "for" __ @Ident)?
    { return { kind: 'solve', prop, unknown: unknown ?? null }; }

// nsolve P [for x] [, n]: certified decimal solutions, n significant digits (10 by default).
NSolveStatement
  = "nsolve" __ prop:Prop unknown:(__ "for" __ @Ident)? digits:(_ "," _ @Term)?
    { return { kind: 'nsolve', prop, unknown: unknown ?? null, digits: digits ?? null }; }

Query
  = prop:Prop _ "?"? { return { kind: 'query', prop }; }

// Anything that is not a proposition is an expression to evaluate: "2*a".
Evaluate
  = expr:Term { return { kind: 'eval', expr }; }

// ------------------------------------------------------------ propositions

Prop = Implies

Implies
  = l:Or r:(_ ("⇒" / "=>") _ @Implies)? { return r ? op('implies', l, r) : l; }

Or
  = h:And t:(_ ("∨" / "or" !IdentChar) _ r:And { return ['or', r]; })* { return fold(h, t); }

And
  = h:Not t:(_ ("∧" / "and" !IdentChar) _ r:Not { return ['and', r]; })* { return fold(h, t); }

Not
  = ("¬" / "not" !IdentChar) _ p:Not { return op('not', p); }
  / Atom

Atom
  = "(" _ p:Prop _ ")" { return p; }
  / Relation

Relation
  = l:Term _ o:RelOp _ r:Term { return op(o, l, r); }
  / t:Term __ "is" __ p:Ident { return op('is:' + p, t); }

SubsetOp
  // ⊂ and subset are accepted for ⊆ (inclusion in the broad sense); a strict inclusion is ⊊.
  = ("⊆" / "⊂" / ("subseteq" / "subset") !IdentChar) { return 'subseteq'; }
  / ("⊊" / "subsetneq" !IdentChar) { return 'subsetneq'; }

RelOp
  = SubsetOp
  / ("∉" / "notin" !IdentChar)   { return 'notin'; }
  / In                           { return 'in'; }
  / ("≤" / "<=")                 { return 'le'; }
  / ("≥" / ">=")                 { return 'ge'; }
  / ("≠" / "!=")                 { return 'neq'; }
  / "<"                          { return 'lt'; }
  / ">"                          { return 'gt'; }
  / "=" !">"                     { return 'eq'; }

In = "∈" / "in" !IdentChar

Forall = "∀" / "forall" !IdentChar

// ------------------------------------------------------------ terms

Term = Additive

// + and - (also between sets: ℝ - {1} is a set difference, decided by the
// engine from the operands), ∪ union, ∖ set difference.
Additive
  = h:Multiplicative t:(_ o:AddOp _ r:Multiplicative { return [o, r]; })*
    { return fold(h, t); }

AddOp
  = "+" { return 'add'; }
  / [−-] { return 'sub'; }
  / ("∪" / "union" !IdentChar) { return 'union'; }
  / ("∖" / "\\") { return 'setminus'; }

// * · / and ∩ intersection (binds tighter than ∪, as usual).
Multiplicative
  = h:Factor t:(_ o:MulOp _ r:Factor { return [o, r]; })*
    { return fold(h, t); }

// A coefficient of a constant is written as on paper: 2ⅈ, √3ⅈ, (1 + √2)ⅈ, 2π, 3ⅇ, πⅈ.
Factor
  = u:Unary cs:(_ @Constant)* { return cs.reduce((t, c) => op('mul', t, c), u); }

Constant
  = "ⅈ" { return op('imag'); }
  / "π" { return op('pi'); }
  / "ⅇ" { return op('euler'); }

MulOp
  = ("*" / "·") { return 'mul'; }
  / "/" { return 'div'; }
  / ("∩" / "inter" !IdentChar) { return 'inter'; }

Unary
  = ("-" / "−") _ u:Unary { return op('neg', u); }
  // A plus sign changes nothing: +∞, +3.
  / "+" _ u:Unary { return u; }
  / Power

Power
  = b:Postfix _ "^" _ e:Unary { return op('pow', b, e); }
  / Postfix

Postfix
  = head:Primary calls:(_ "(" _ @TermList _ ")")*
    { return calls.reduce((f, args) => op('apply', f, ...args), head); }

Primary
  = Number
  / ("π" / "pi" !IdentChar) { return op('pi'); }
  // ⅇ: Euler's number (e is left free for the user's own objects, as i is for ⅈ).
  / "ⅇ" { return op('euler'); }
  / name:BuiltinName _ "(" _ a:Term _ ")" { return op('fn:' + name, a); }
  // round / floor / ceil (e, n): exact rounding at the n-th decimal place (0 by default).
  / name:RoundingName _ "(" _ a:Term places:(_ "," _ @Term)? _ ")"
    { return op('fn:' + name, a, places ?? { t: 'num', p: 0n, q: 1n }); }
  // approx(e, n): decimal value with n significant digits (10 by default).
  / "approx" _ "(" _ a:Term digits:(_ "," _ @Term)? _ ")"
    { return op('fn:approx', a, digits ?? { t: 'num', p: 10n, q: 1n }); }
  // solve(P) or solve(P for x): the set of solutions, to use as a value.
  / "solve" _ "(" _ prop:Prop unknown:(__ "for" __ @Ident)? _ ")"
    { return unknown ? op('solve', prop, { t: 'sym', name: unknown }) : op('solve', prop); }
  / "nsolve" _ "(" _ prop:Prop unknown:(__ "for" __ @Ident)? digits:(_ "," _ @Term)? _ ")"
    {
      const n = digits ?? { t: 'num', p: 10n, q: 1n };
      return unknown ? op('nsolve', prop, n, { t: 'sym', name: unknown }) : op('nsolve', prop, n);
    }
  / ("∞" / "oo" !IdentChar) { return op('inf'); }
  // ⅈ: the imaginary unit (i is left free for the user's own objects).
  / "ⅈ" { return op('imag'); }
  / "∅" { return op('finite'); }
  / "√" _ a:Primary { return op('fn:sqrt', a); }
  // |x|: absolute value (modulus for a complex), same as abs(x). Nests: |a - |b||.
  / "|" _ a:Term _ "|" { return op('fn:abs', a); }
  / Interval
  / SetConst
  / ("𝒫" / "Pow" !IdentChar) _ "(" _ e:Term _ ")" { return op('Pow', e); }
  / ("𝓕_A" / "App" !IdentChar) _ "(" _ a:Term _ Arrow _ b:Term _ ")" { return op('FA', a, b); }
  / ("𝓕" / "Fun" !IdentChar) _ "(" _ a:Term _ Arrow _ b:Term _ ")" { return op('Fun', a, b); }
  / "{" _ items:TermList? _ "}" { return op('finite', ...(items ?? [])); }
  / "(" _ t:Term _ ")" { return t; }
  / name:Ident { return { t: 'sym', name }; }

Arrow = "→" / "->"

BuiltinName
  = name:$("sqrt" / "exp" / "ln" / "sin" / "cos" / "tan" / "abs") !IdentChar { return name; }

RoundingName
  = name:$("round" / "floor" / "ceil") !IdentChar { return name; }

Interval
  = o:[[\]] _ a:Term _ "," _ b:Term _ c:[[\]]
    {
      const kind = (o === '[' ? 'c' : 'o') + (c === ']' ? 'c' : 'o');
      return op('i' + kind, a, b);
    }

// ℝ₊, ℝ*, ℝ₊* (RR+, RR*, RR+* in ASCII): a sign mark only when no operand follows (RR + 1 is an addition).
SetConst
  = base:SetBase plus:("₊" / "+" !(_ OperandStart))? star:("*" !(_ OperandStart))?
    {
      const set = signedSet(base, plus !== null, star !== null);
      if (!set) error('ℂ has no order: ℂ₊ is not defined (ℂ* is ℂ ∖ {0})');
      return set;
    }

// Letters are not an operand start here: RR+ inter ZZ is ℝ₊ ∩ ℤ (and RR + x is a non-sense anyway).
OperandStart = [0-9(\[{√πⅈⅇ∞|]

SetBase
  = ("ℕ" / "NN" !IdentChar) { return { t: 'set', name: 'N' }; }
  / ("ℤ" / "ZZ" !IdentChar) { return { t: 'set', name: 'Z' }; }
  / ("ℚ" / "QQ" !IdentChar) { return { t: 'set', name: 'Q' }; }
  / ("ℝ" / "RR" !IdentChar) { return { t: 'set', name: 'R' }; }
  / ("ℂ" / "CC" !IdentChar) { return { t: 'set', name: 'C' }; }

// Integers and decimals, with a point as decimal separator. A decimal is read
// as an exact rational: 2.5 is 25/10 (reduced to 5/2 later), never a float.
Number
  = i:$[0-9]+ f:("." @$[0-9]+)?
    { return f === null ? { t: 'num', p: BigInt(i), q: 1n } : { t: 'num', p: BigInt(i + f), q: 10n ** BigInt(f.length) }; }

TermList = h:Term t:(_ "," _ @Term)* { return [h, ...t]; }

IdentList = h:Ident t:(_ "," _ @Ident)* { return [h, ...t]; }

Ident
  = name:$([a-zA-Z] IdentChar*) !{ return KEYWORDS.has(name); } { return name; }

IdentChar = [a-zA-Z0-9_']

_ = [ \t]*
__ = [ \t]+
