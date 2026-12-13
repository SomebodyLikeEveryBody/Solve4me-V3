/*
 * Giac (computer algebra), compiled to WebAssembly. Loaded lazily the first
 * time a computation needs it.
 *
 * Giac's JS glue expects a browser page; a few globals are stubbed so the
 * same build runs under Node (and in a Web Worker).
 */
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { join } from 'node:path';
import { show, type Term } from '../core/terms';

type Eval = (cmd: string) => string;
let giacPromise: Promise<Eval> | null = null;

export function vendorDir(): string {
  return process.env.S4M_VENDOR ?? join(__dirname, '..', 'vendor');
}

function loadGiac(): Promise<Eval> {
  return new Promise((resolve) => {
    const g = globalThis as Record<string, unknown>;
    g.window ??= globalThis;
    g.innerWidth ??= 800;
    g.innerHeight ??= 600;
    g.document ??= {
      getElementById: () => null,
      createElement: () => ({ getContext: () => null, style: {} }),
      addEventListener() {},
      body: { appendChild() {} },
    };
    const module = {
      wasmBinary: readFileSync(join(vendorDir(), 'giac.wasm')),
      print() {},
      printErr() {},
      onRuntimeInitialized() {
        const ccall = (module as unknown as { ccall: (...a: unknown[]) => string }).ccall;
        resolve((cmd) => ccall('caseval', 'string', ['string'], [cmd]));
      },
    };
    g.__giacModule = module;
    createRequire(__filename)(join(vendorDir(), 'giac.iife.cjs'));
  });
}

export function giac(): Promise<Eval> {
  giacPromise ??= loadGiac();
  return giacPromise;
}

// ------------------------------------------------------------------ S4M ↔ Giac

/** S4M term → Giac expression. User names are prefixed so they never collide with Giac's (e, i, D…). */
export function toGiac(t: Term): string {
  switch (t.t) {
    case 'num': return t.q === 1n ? `${t.p}` : `(${t.p}/${t.q})`;
    case 'sym': return `s4m_${t.name}`;
    case 'op': {
      const a = t.args.map(toGiac);
      switch (t.op) {
        case 'add': return `(${a[0]}+${a[1]})`;
        case 'sub': return `(${a[0]}-${a[1]})`;
        case 'mul': return `(${a[0]}*${a[1]})`;
        case 'div': return `(${a[0]}/${a[1]})`;
        case 'neg': return `(-${a[0]})`;
        case 'pow': return `(${a[0]}^${a[1]})`;
      }
    }
  }
  throw new Error(`Non traduisible pour Giac : ${show(t)}`);
}

/** Giac output → readable text with the user's names back. */
export function fromGiac(s: string): string {
  return s
    .replace(/s4m_/g, '')
    .replace(/sqrt\(([^()]+)\)/g, '√$1')
    .replace(/\*/g, '·')
    .replace(/\(-i\)/g, '(−i)');
}

function variablesOf(t: Term, out = new Set<string>()): Set<string> {
  if (t.t === 'sym') out.add(t.name);
  if (t.t === 'op') t.args.forEach((a) => variablesOf(a, out));
  return out;
}

/** Factorisation over ℚ, ℝ or ℂ — the field is always explicit. */
export async function factorOver(expr: Term, field: 'Q' | 'R' | 'C'): Promise<string> {
  const vars = [...variablesOf(expr)];
  if (vars.length !== 1) throw new Error('factor : un polynôme à une seule variable est attendu');
  const ev = await giac();
  const x = `s4m_${vars[0]}`;
  const p = toGiac(expr);
  const giacError = (r: string) => /error|Error|undef/.test(r);

  if (field === 'C') {
    const r = ev(`cfactor(${p})`);
    if (giacError(r)) throw new Error(`Giac : ${r}`);
    return fromGiac(r);
  }

  // Over ℚ: Giac's factors() returns [f1, m1, f2, m2, …] with irreducible fi ∈ ℚ[x].
  const list = ev(`factors(${p})`);
  if (giacError(list)) throw new Error(`Giac : ${list}`);
  const items = splitTopLevel(list.replace(/^\[|\]$/g, ''));
  const pairs: [string, number][] = [];
  for (let i = 0; i < items.length; i += 2) pairs.push([items[i], Number(items[i + 1])]);

  const parts: string[] = [];
  for (const [f, m] of pairs) {
    const pieces = field === 'Q' ? [f] : realFactors(ev, f, x);
    for (const piece of pieces) parts.push(m > 1 ? `(${piece})^${m}` : `(${piece})`);
  }
  // A constant factor is printed first, without parentheses.
  const out = parts.map((s) => (/^\(-?\d+\)$/.test(s) ? s.slice(1, -1) : s)).join('*');
  return fromGiac(out);
}

/** Splits one irreducible factor of ℚ[x] over ℝ: a linear factor per real root, then conjugate pairs. */
function realFactors(ev: Eval, f: string, x: string): string[] {
  const deg = Number(ev(`degree(${f},${x})`));
  if (!(deg >= 2)) return [f];
  const roots = splitTopLevel(ev(`csolve(${f}=0,${x})`).replace(/^list\[|\]$/g, ''));
  if (roots.length !== deg) return [f]; // Giac could not find exact roots: keep the factor
  const real = roots.filter((r) => ev(`im(${r})`) === '0');
  const complex = roots.filter((r) => ev(`im(${r})`) !== '0');
  const out = real.map((r) => ev(`${x}-(${r})`));
  const used = new Set<number>();
  complex.forEach((z, i) => {
    if (used.has(i)) return;
    const j = complex.findIndex((w, k) => k !== i && !used.has(k) && ev(`simplify((${w})-conj(${z}))`) === '0');
    if (j < 0) return;
    used.add(i).add(j);
    out.push(ev(`simplify(expand((${x}-(${z}))*(${x}-(${complex[j]}))))`));
  });
  return used.size === complex.length ? out : [f];
}

function splitTopLevel(s: string): string[] {
  const out: string[] = [];
  let depth = 0;
  let cur = '';
  for (const c of s) {
    if (c === '(' || c === '[') depth++;
    if (c === ')' || c === ']') depth--;
    if (c === ',' && depth === 0) {
      out.push(cur.trim());
      cur = '';
    } else cur += c;
  }
  if (cur.trim()) out.push(cur.trim());
  return out;
}

