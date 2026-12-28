// S4M console syntax (proof of concept).
// A line is a statement: a declaration, a hypothesis, a question (a
// proposition) or an expression to evaluate.
// Every construction has a Unicode form and an ASCII alias:
//   ∈ in   ∉ notin   ⊂ subset   ≤ <=   ≥ >=   ≠ !=   ∧ and   ∨ or   ¬ not
//   ⇒ =>   ∀ forall   → ->   ℝ RR   ℕ NN   ℤ ZZ   ℚ QQ   ℂ CC
//   𝒫(E) Pow(E)   𝓕_A(A → B) App(A -> B)   𝓕(A → B) Fun(A -> B)

{{
  const KEYWORDS = new Set([
    'Let', 'Assume', 'Theorem', 'Unset', 'why', 'Why', 'is', 'in', 'notin', 'subset',
    'and', 'or', 'not', 'such', 'that', 'st', 'over', 'forall', 'forward', 'approx', 'pi',
    'sqrt', 'exp', 'ln', 'sin', 'cos', 'tan', 'abs', 'round', 'floor', 'ceil', 'union', 'inter',
  ]);
  const op = (o, ...args) => ({ t: 'op', op: o, args });
  const fold = (head, tail) => tail.reduce((l, [o, r]) => op(o, l, r), head);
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
  / Query
  / Evaluate

// ------------------------------------------------------------ statements

LetStatement
  = "Let" __ name:Ident _ ":=" _ value:Term
    { return { kind: 'let-def', name, value }; }
  / "Let" __ name:Ident _ ":" _ sort:Ident
    { return { kind: 'let-sort', name, sort }; }
  / "Let" __ names:IdentList _ In _ set:Term cond:(_ SuchThat _ @Prop)?
    { return { kind: 'let-in', names, set, cond: cond ?? null }; }

SuchThat = "such" __ "that" !IdentChar / "st" !IdentChar

AssumeStatement
  = "Assume" __ prop:Prop { return { kind: 'assume', prop }; }

TheoremStatement
  = "Theorem" __ name:Ident _ fwd:("(" _ "forward" _ ")")? _ ":" _ Forall _ vars:TheoremVars body:Prop
    { return { kind: 'theorem', name, forward: fwd !== null, vars, body }; }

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

RelOp
  = ("∉" / "notin" !IdentChar)   { return 'notin'; }
  / In                           { return 'in'; }
  / ("⊂" / "⊆" / "subset" !IdentChar) { return 'subset'; }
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
  = h:Unary t:(_ o:MulOp _ r:Unary { return [o, r]; })*
    { return fold(h, t); }

MulOp
  = ("*" / "·") { return 'mul'; }
  / "/" { return 'div'; }
  / ("∩" / "inter" !IdentChar) { return 'inter'; }

Unary
  = ("-" / "−") _ u:Unary { return op('neg', u); }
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
  / name:BuiltinName _ "(" _ a:Term _ ")" { return op('fn:' + name, a); }
  // round / floor / ceil (e, n): exact rounding at the n-th decimal place (0 by default).
  / name:RoundingName _ "(" _ a:Term places:(_ "," _ @Term)? _ ")"
    { return op('fn:' + name, a, places ?? { t: 'num', p: 0n, q: 1n }); }
  // approx(e, n): decimal value with n significant digits (10 by default).
  / "approx" _ "(" _ a:Term digits:(_ "," _ @Term)? _ ")"
    { return op('fn:approx', a, digits ?? { t: 'num', p: 10n, q: 1n }); }
  / "√" _ a:Primary { return op('fn:sqrt', a); }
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

SetConst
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
