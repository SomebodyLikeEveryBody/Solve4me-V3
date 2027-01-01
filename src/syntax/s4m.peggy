// S4M console syntax (proof of concept).
// A line is a statement: a declaration, a hypothesis, a question (a
// proposition) or an expression to evaluate.
// Every construction has a Unicode form and an ASCII alias:
//   ∈ in   ∉ notin   ⊆ subseteq (⊂ subset)   ⊊ subsetneq   ≤ <=   ≥ >=   ≠ !=   ∧ and   ∨ or   ¬ not
//   ⇒ =>   ∀ forall   → ->   ℝ RR   ℕ NN   ℤ ZZ   ℚ QQ   ℂ CC
//   𝒫(E) Pow(E)   𝓕_A(A → B) App(A -> B)   𝓕(A → B) Fun(A -> B)
//   ƒ(A → B, x ↦ g(x)) fn(A -> B, x |-> g(x))   D_f dom(f)   Im_f im(f)   Src_f src(f)   Tgt_f tgt(f)

{{
  const KEYWORDS = new Set([
    'Let', 'Assume', 'Theorem', 'Unset', 'why', 'Why', 'is', 'in', 'notin', 'subset', 'subseteq', 'subsetneq',
    'and', 'or', 'not', 'such', 'that', 'st', 'over', 'forall', 'forward', 'approx', 'pi',
    'sqrt', 'exp', 'ln', 'sin', 'cos', 'tan', 'abs', 'arcsin', 'arccos', 'arctan', 'asin', 'acos', 'atan', 'round', 'floor', 'ceil', 'union', 'inter',
    'solve', 'nsolve', 'for', 'oo', 'fn', 'within', 'dom', 'im', 'src', 'tgt', 'if', 'otherwise', 'lim', 'derivative', 'deriv', 'variations', 'max', 'min', 'increasing', 'decreasing', 'strictly', 'on', 'graph', 'asymptotes', 'bounded', 'above', 'below', 'monotonic', 'constant', 'at', 'positive', 'negative', 'nonnegative', 'nonpositive',
  ]);
  const op = (o, ...args) => ({ t: 'op', op: o, args });
  const fold = (head, tail) => tail.reduce((l, [o, r]) => op(o, l, r), head);
  /** Products written with a space (jmul) as plain products, where no object is known (theorems). */
  const plainProducts = (t) => t.t === 'op' ? { ...t, op: t.op === 'jmul' ? 'mul' : t.op, args: t.args.map(plainProducts) } : t;
  /** The last number of a product or quotient written on its left: 3 in 1/3, to refuse "1/3 4". */
  const endsWithNumber = (t) => t.t === 'num' || (t.t === 'op' && ['mul', 'div', 'jmul'].includes(t.op) && endsWithNumber(t.args[t.args.length - 1]));
  const ZERO = { t: 'num', p: 0n, q: 1n };
  const INF = op('inf');
  const R = { t: 'set', name: 'R' };
  /** The rule of a function, its variable x bound: { t: 'var' } (never a declared object). */
  const bind = (t, x) => t.t === 'sym' && t.name === x ? { t: 'var', name: x } : t.t === 'op' ? { ...t, args: t.args.map((a) => bind(a, x)) } : t;
  /** ƒ(A → B, x ↦ g(x)); a set to be deduced is auto(S), S the largest set it may be. */
  const lambda = (x, body, start, arrival) => op('lambda', { t: 'var', name: x }, bind(body, x), start, arrival);
  /**
   * S₊ (non-negative), S* (non-zero), S₊* (positive), for S among ℕ ℤ ℚ ℝ ℂ:
   *   ℝ₊ = [0, +∞[, ℝ₊* = ]0, +∞[, ℝ* = ℝ ∖ {0}, ℤ₊ = ℤ ∩ [0, +∞[, ℕ₊ = ℕ…
   * ℂ has no order: ℂ* exists, ℂ₊ does not (null: refused by the caller).
   */
  /** ⅈ, π, ⅇ, or a multiple of one (2ⅈ). */
  function isConstant(t) {
    if (t.t !== 'op') return false;
    if (t.op === 'imag' || t.op === 'pi' || t.op === 'euler') return true;
    return t.op === 'mul' && t.args[0].t === 'num' && isConstant(t.args[1]);
  }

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
  / AboutStatement
  / WhyStatement
  / FactorStatement
  / SolveStatement
  / NSolveStatement
  / VariationsStatement
  / GraphStatement
  / AsymptotesStatement
  / Query
  / Evaluate

// ------------------------------------------------------------ statements

LetStatement
  // ":=" may be typed with a space (": ="): a colon followed by "=" has no other meaning.
  = "Let" __ name:Ident _ ":" _ "=" _ value:Term
    { return { kind: 'let-def', name, value }; }
  // Let f(x) := g(x): short for Let f := ƒ(x ↦ g(x)), sets deduced in ℝ.
  / "Let" __ name:Ident _ "(" _ x:Ident _ ")" _ ":" _ "=" _ body:Rule
    { return { kind: 'let-def', name, value: lambda(x, body, op('auto', R), op('auto', R)) }; }
  / "Let" __ name:Ident _ ":" _ sort:Ident !(_ [(^*/+\-,])
    { return { kind: 'let-sort', name, sort }; }
  // Let f : <a value>: most likely Let f := <value> was meant.
  / "Let" __ name:Ident _ ":" _ Term
    { error(`Let ${name} : S declares ${name} of the sort S (Let G : Set); to define ${name}, write Let ${name} := …`); }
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
    { return { kind: 'theorem', name, title, forward: fwd !== null, vars, body: plainProducts(body) }; }

TheoremTitle
  = '"' text:$[^"]+ '"' { return text.trim(); }

// "∀ E, S, E ∈ 𝒫(S) ⇒ …": a name is a variable as long as it is not the
// start of the body (i.e. not followed by a relation, "is" or "(").
TheoremVars
  = (@v:Ident !(_ (RelOp / "is" !IdentChar / "(")) _ "," _)+

UnsetStatement
  = "Unset" __ name:Ident { return { kind: 'unset', name }; }

// about x: what is known about x (its declaration, definition, hypotheses);
// about x, all: also the facts the engine deduced.
AboutStatement
  = "about" __ name:Ident all:(_ "," _ "all")? _ !.
    { return { kind: 'about', name, all: all !== null }; }

WhyStatement
  = ("why" / "Why") __ prop:Prop _ "?"? { return { kind: 'why', prop }; }

FactorStatement
  = "factor" _ "(" _ expr:Term _ ")" __ "over" __ field:SetConst
    { return { kind: 'factor', expr, field: field.name }; }

// solve P, or solve P for x when P has several objects.
SolveStatement
  = "solve" __ prop:SolveTarget unknown:(__ "for" __ @Ident)?
    { return { kind: 'solve', prop, unknown: unknown ?? null }; }

// variations f [on I]: the table of variations of f, on its start set (or on I:
// a restriction when I ⊆ Src_f, an extension otherwise, said so).
VariationsStatement
  = "variations" __ f:Term on:(__ "on" __ @Term)? _ !.
    { return { kind: 'eval', expr: op('variations', f, on ?? op('keep')) }; }

// asymptotes f [on I]: vertical, horizontal and oblique asymptotes, parabolic branches.
AsymptotesStatement
  = "asymptotes" __ f:Term on:(__ "on" __ @Term)? _ !.
    { return { kind: 'eval', expr: op('asymptotes', f, on ?? op('keep')) }; }

// graph f [on I]: the graph of f, drawn in the notebook (from its table of variations).
GraphStatement
  = "graph" __ f:Term on:(__ "on" __ @Term)? _ !.
    { return { kind: 'eval', expr: op('graph', f, on ?? op('keep')) }; }

// nsolve P [for x] [, n]: certified decimal solutions, n significant digits (10 by default).
NSolveStatement
  = "nsolve" __ prop:SolveTarget unknown:(__ "for" __ @Ident)? digits:(_ "," _ @Term)?
    { return { kind: 'nsolve', prop, unknown: unknown ?? null, digits: digits ?? null }; }

// What solve and nsolve take: an equation or an inequality, or an expression E alone,
// which stands for E = 0 (its zeros), as in Giac.
SolveTarget
  = Prop
  / e:Term { return op('eq', e, { t: 'num', p: 0n, q: 1n }); }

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
  // A chain: -π < Im(z) ≤ π is -π < Im(z) ∧ Im(z) ≤ π.
  = l:Term _ o:RelOp _ m:Term _ o2:RelOp _ r:Term { return op('and', op(o, l, m), op(o2, m, r)); }
  / l:Term _ o:RelOp _ r:Term { return op(o, l, r); }
  // f is increasing on I, f is strictly decreasing on I: decided by the sign of ∂f.
  // f is monotonic on I (increasing or decreasing), f is constant on I.
  / f:Term __ "is" __ strict:("strictly" __)? dir:("increasing" / "decreasing" / "monotonic" / "constant") !IdentChar __ "on" __ I:Term
    { return op('monotone', f, I, { t: 'num', p: dir === 'increasing' ? 1n : dir === 'decreasing' ? -1n : dir === 'monotonic' ? 2n : 0n, q: 1n }, { t: 'num', p: strict ? 1n : 0n, q: 1n }); }
  // f is positive [on I] (> 0), negative (< 0), nonnegative (≥ 0), nonpositive (≤ 0).
  / f:Term __ "is" __ k:("positive" / "negative" / "nonnegative" / "nonpositive") !IdentChar I:(__ "on" __ @Term)?
    { return op('signed', f, I ?? op('keep'), { t: 'num', p: k === 'positive' ? 1n : k === 'negative' ? -1n : k === 'nonnegative' ? 2n : -2n, q: 1n }); }
  // f is continuous at a, f is differentiable at a.
  / f:Term __ "is" __ k:("continuous" / "differentiable") !IdentChar __ "at" __ a:Term
    { return op('regularAt', f, a, { t: 'num', p: k === 'continuous' ? 0n : 1n, q: 1n }); }
  // f is continuous [on I], f is differentiable [on I]: on all of its start set (or of I).
  / f:Term __ "is" __ k:("continuous" / "differentiable") !IdentChar __ "on" __ I:Term
    { return op('regular', f, I, { t: 'num', p: k === 'continuous' ? 0n : 1n, q: 1n }); }
  // f is bounded [above / below] [on I]: decided by the table of variations.
  / f:Term __ "is" __ "bounded" !IdentChar dir:(__ @("above" / "below") !IdentChar)? I:(__ "on" __ @Term)?
    {
      // Plainly "f is bounded": the property of the theorems too (a declared f), decided by the table for a rule.
      if (!dir && !I) return op('is:bounded', f);
      return op('bounded', f, I ?? op('keep'), { t: 'num', p: dir === 'above' ? 1n : dir === 'below' ? -1n : 0n, q: 1n });
    }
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
// A space between two factors is a product too, as on paper: 2 cos(x), π cos(x), a b
// (ab is a name). Read like ·, from left to right: 1/2 y is (1/2)·y, while 1/2y,
// glued, is 1/(2·y). Not before - or + (x -y is a subtraction) nor |.
Multiplicative
  = h:Factor t:(_ o:MulOp _ r:Factor { return [o, r]; } / __ ![−\-+|] r:Factor { return ['jmul', r]; })*
    {
      let l = h;
      for (const [o, r] of t) {
        if (o === 'jmul' && r.t === 'num' && endsWithNumber(l)) error(`two numbers side by side: write ${text().trim().split(/\s+/).slice(-2).join('·')} for a product, or one number without the space`);
        l = op(o, l, r);
      }
      return l;
    }

// A coefficient of a constant is written as on paper: 2ⅈ, √3ⅈ, (1 + √2)ⅈ, 2π, 3ⅇ, πⅈ.
Factor
  = u:Unary cs:(_ @Constant)* r:(&{ return cs.length > 0 || isConstant(u); } &"√" @Power)? s:(_ @SetConst)? {
      // 2ⅈ, ⅈπ; a radical right after a constant multiplies it: ⅈ√3, 2ⅈ√3.
      if (s && u.t === 'set') error(`${text().trim()}: two sets side by side have no meaning (there is no Cartesian product yet); write them with ∩, ∪ or +`);
      const c = cs.reduce((t, c) => op('mul', t, c), u);
      const t = r ? op('mul', c, r) : c;
      return s ? op('mul', t, s) : t; // 2ℤ, ⅈℝ₊, πℤ: a multiple of a set
    }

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
  // A number written right before what it multiplies, as on paper: 2x, 3x^2, 2(x + 1), 2√3.
  = c:Number &[a-zA-Z(√ℕℤℚℝℂ] u:Power { return op('mul', c, u); }
  / b:Postfix _ "^" _ e:Unary { return op('pow', b, e); }
  / Postfix

Postfix
  = head0:Primary primes:$"'"* calls:(_ "(" _ @TermList _ ")")* r:Restriction?
    {
      // f', f'': the derivative, ∂f, ∂^2f (then f'(2) is (∂f)(2)).
      const head = primes.length ? op('deriv', head0, { t: 'num', p: BigInt(primes.length), q: 1n }) : head0;
      // After a constant, parentheses multiply: ⅈ(1 + √2), π(x + 1).
      if (isConstant(head) && calls.length) {
        if (calls.some((args) => args.length !== 1)) error('(…, …) after a constant: a product needs one expression');
        const product = calls.reduce((g, args) => op('mul', g, args[0]), head);
        return r ? op('restrict', product, r[0], r[1] ?? op('keep')) : product;
      }
      const f = calls.reduce((g, args) => op('apply', g, ...args), head);
      return r ? op('restrict', f, r[0], r[1] ?? op('keep')) : f;
    }

// f|_A: f restricted to A (same arrival set); f|_A→B: to A, with the arrival set B.
Restriction
  = "|_" _ a:Primary b:(_ Arrow _ @Primary)? { return [a, b]; }

Primary
  = Number
  / ("π" / "pi" !IdentChar) { return op('pi'); }
  // ⅇ: Euler's number (e is left free for the user's own objects, as i is for ⅈ).
  / "ⅇ" { return op('euler'); }
  / name:BuiltinName _ "(" _ a:Term _ ")" { return op('fn:' + name, a); }
  // cos x: the argument goes in parentheses (cos x y would be ambiguous).
  / name:BuiltinName __ &[a-zA-Z0-9πⅇⅈ√] arg:$[^ \t+\-*/·)=<>,]+ { error(`${name} ${arg}: write ${name}(${arg}), the argument in parentheses`); }
  // round / floor / ceil (e, n): exact rounding at the n-th decimal place (0 by default).
  / name:RoundingName _ "(" _ a:Term places:(_ "," _ @Term)? _ ")"
    { return op('fn:' + name, a, places ?? { t: 'num', p: 0n, q: 1n }); }
  // approx(e, n): decimal value with n significant digits (10 by default).
  / "approx" _ "(" _ a:Term digits:(_ "," _ @Term)? _ ")"
    { return op('fn:approx', a, digits ?? { t: 'num', p: 10n, q: 1n }); }
  // solve(P) or solve(P for x): the set of solutions, to use as a value.
  / "solve" _ "(" _ prop:SolveTarget unknown:(__ "for" __ @Ident)? _ ")"
    { return unknown ? op('solve', prop, { t: 'sym', name: unknown }) : op('solve', prop); }
  / "nsolve" _ "(" _ prop:SolveTarget unknown:(__ "for" __ @Ident)? digits:(_ "," _ @Term)? _ ")"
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
  // {x ∈ A | P}: the elements of A for which P holds (x is bound).
  / "{" _ x:Ident _ In _ set:Term _ "|" _ p:Prop _ "}" { return op('builder', { t: 'var', name: x }, set, bind(p, x)); }
  // {g(x) | x ∈ S}: the values of g(x) for x in S (x is bound): {n^2 + 1 | n ∈ ℕ}, {2k + 1 | k ∈ ℤ}.
  / "{" _ e:Term _ "|" _ x:Ident _ In _ set:Term _ "}" { return op('setof', { t: 'var', name: x }, bind(e, x), set); }
  / "{" _ items:TermList? _ "}" { return op('finite', ...(items ?? [])); }
  // Re(z), Im(z): real part, imaginary part.
  / "Re" _ "(" _ z:Term _ ")" { return op('fn:re', z); }
  / "Im" _ "(" _ z:Term _ ")" { return op('fn:im', z); }
  // ƒ(A → B, x ↦ g(x)): a function given by its sets and its rule; ƒ(x ↦ g(x)): sets deduced,
  // within ℝ → ℝ, or within the sets given after "within".
  / ("ƒ" / "fn" !IdentChar) _ "(" _ sets:(@Term _ Arrow _ @Term _ "," _)? x:Ident _ MapsTo _ body:Rule
      within:(__ "within" __ @Term _ Arrow _ @Term)? _ ")"
    {
      if (sets && within) error('ƒ: give the sets either before the rule (exact sets) or after "within" (largest sets), not both');
      const [start, arrival] = sets ?? (within ? [op('auto', within[0]), op('auto', within[1])] : [op('auto', R), op('auto', R)]);
      return lambda(x, body, start, arrival);
    }
  // ƒ(A → B, f): the rule of f with other sets (a restriction, or an extension).
  / ("ƒ" / "fn" !IdentChar) _ "(" _ a:Term _ Arrow _ b:Term _ "," _ f:Term _ ")" { return op('restrict', f, a, b); }
  // D_f (dom(f) in ASCII): the set of the elements that have an image by f.
  // D_∂f, Im_∂f, Src_∂f, Tgt_∂f: of a derivative.
  / "D_" d:Derivative { return op('dom', d); }
  / "Im_" d:Derivative { return op('imof', d); }
  / "Src_" d:Derivative { return op('srcof', d); }
  / "Tgt_" d:Derivative { return op('tgtof', d); }
  / "D_" name:Ident { return op('dom', { t: 'sym', name }); }
  / "dom" _ "(" _ f:Term _ ")" { return op('dom', f); }
  // Im_f (im(f) in ASCII): the image of f, f(D_f).
  / "Im_" name:Ident { return op('imof', { t: 'sym', name }); }
  / "im" _ "(" _ f:Term _ ")" { return op('imof', f); }
  // Src_f, Tgt_f (src(f), tgt(f) in ASCII): the start set and the arrival set of f.
  / "Src_" name:Ident { return op('srcof', { t: 'sym', name }); }
  / "Tgt_" name:Ident { return op('tgtof', { t: 'sym', name }); }
  / "src" _ "(" _ f:Term _ ")" { return op('srcof', f); }
  / "tgt" _ "(" _ f:Term _ ")" { return op('tgtof', f); }
  // variations(f), variations(f, on I): the table of variations (a statement of its own).
  / "variations" _ "(" _ f:Term on:(_ "," _ "on" __ @Term)? _ ")" { return op('variations', f, on ?? op('keep')); }
  / "graph" _ "(" _ f:Term on:(_ "," _ "on" __ @Term)? _ ")" { return op('graph', f, on ?? op('keep')); }
  / "asymptotes" _ "(" _ f:Term on:(_ "," _ "on" __ @Term)? _ ")" { return op('asymptotes', f, on ?? op('keep')); }
  // max(f), min(f), max(f, I), min(f, I): the extremum of a function, on its start set or on I.
  / m:("max" / "min") !IdentChar _ "(" _ f:Term on:(_ "," _ @Term)? _ ")" { return op(m === 'max' ? 'fmax' : 'fmin', f, on ?? op('keep')); }
  // lim(g, x → a), lim(g, x → a⁺), lim(g, x → -∞); lim(f, a) for a function.
  / "lim" _ "(" _ g:Term _ "," _ x:Ident _ Arrow _ p:LimitPoint _ ")" { return op('lim', g, { t: 'sym', name: x }, p[0], p[1]); }
  / "lim" _ "(" _ f:Term _ "," _ p:LimitPoint _ ")" { return op('limf', f, p[0], p[1]); }
  // ∂f: the derivative of a function (an application); ∂(g): of an expression; ∂_x(g): with respect to x;
  // ∂^n: of order n. ∂f(2) is (∂f)(2).
  / Derivative
  // derivative(f), derivative(f, n), derivative(g, x), derivative(g, x, n); deriv is the short name.
  / ("derivative" / "deriv") !IdentChar _ "(" _ a:Term b:(_ "," _ @Term)? c:(_ "," _ @Term)? _ ")"
    {
      const isOrder = (t) => t && t.t === 'num' && t.q === 1n && t.p > 0n;
      if (b && !isOrder(b) && b.t !== 'sym') error('derivative(g, x, n): the second argument is the variable or the order');
      if (c && !isOrder(c)) error('derivative(g, x, n): the order n is a positive integer');
      const n = isOrder(b) ? b : c ?? { t: 'num', p: 1n, q: 1n };
      return b && b.t === 'sym' ? op('pderiv', a, b, n) : op('deriv', a, n);
    }
  / "(" _ t:Term _ ")" { return t; }
  / name:Ident { return { t: 'sym', name }; }

Derivative
  = "∂" sub:("_" @Ident)? pw:("^" @$[0-9]+)? _ arg:("(" _ @Term _ ")" / Derivative / n:Ident { return { t: 'sym', name: n }; })
    {
      const n = { t: 'num', p: BigInt(pw ?? '1'), q: 1n };
      if (n.p === 0n) error('∂^0: the order of a derivative is at least 1');
      return sub ? op('pderiv', arg, { t: 'sym', name: sub }, n) : op('deriv', arg, n);
    }

// The point of a limit: ±∞, or a number, possibly from one side (0⁺, 0⁻; 0+, 0- in ASCII).
LimitPoint
  = s:("+" / "-")? _ ("∞" / "oo" !IdentChar) { return [s === '-' ? op('neg', op('inf')) : op('inf'), { t: 'num', p: 0n, q: 1n }]; }
  / a:Term side:(_ @("⁺" / "⁻" / "+" / "-") &(_ (")" / ",")))?
    { return [a, { t: 'num', p: side === '⁺' || side === '+' ? 1n : side ? -1n : 0n, q: 1n }]; }

Arrow = "→" / "->"

MapsTo = "↦" / "|->"

// The rule of a function: one expression, or pieces "e if condition", separated by commas,
// the last one possibly "e otherwise": x^2 if x < 0, 2x + 1 if 0 ≤ x < 3, 7 otherwise.
Rule
  = first:Piece rest:(_ "," _ @Piece)* { return op('pieces', first, ...rest); }
  / Term

Piece
  = e:Term __ "if" __ c:Prop { return op('piece', e, c); }
  / e:Term __ "otherwise" !IdentChar { return op('piece', e, op('otherwise')); }

// arcsin, arccos, arctan; asin, acos, atan are their short names.
BuiltinName
  = name:$("sqrt" / "exp" / "ln" / "sin" / "cos" / "tan" / "abs" / "arcsin" / "arccos" / "arctan") !IdentChar { return name; }
  / name:$("asin" / "acos" / "atan") !IdentChar { return 'arc' + name.slice(1); }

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
// It keeps its decimals for display: 0.33 is shown 0.33, not 33/100.
Number
  = i:$[0-9]+ f:("." @$[0-9]+)?
    { return f === null ? { t: 'num', p: BigInt(i), q: 1n } : { t: 'num', p: BigInt(i + f), q: 10n ** BigInt(f.length), decimals: f.length }; }

TermList = h:Term t:(_ "," _ @Term)* { return [h, ...t]; }

IdentList = h:Ident t:(_ "," _ @Ident)* { return [h, ...t]; }

Ident
  = name:$([a-zA-Z] IdentChar*) !{ return KEYWORDS.has(name); } { return name; }

IdentChar = [a-zA-Z0-9_']

_ = [ \t]*
__ = [ \t]+
