/*
 * Independence: look for two assignments of the generic objects that
 * satisfy every hypothesis about them, one making the proposition true and
 * one making it false. Found → Independent (the hypotheses do not settle
 * it). Not found → we say nothing (Unknown).
 *
 * Only numbers are tried, from the sets the objects were declared in.
 */
import { decide } from './deciders';
import type { KB } from './kb';
import { canonical, num, replaceSymbols, symbolsOf, type Term } from './terms';

export interface Witnesses {
  whenTrue: Map<string, Term>;
  whenFalse: Map<string, Term>;
  /**
   * When set, the example is not a value: the map gives an interval where such
   * a value exists, and this is why (the intermediate value theorem).
   */
  someTrue?: string;
  someFalse?: string;
}

export const REALS = [0n, 1n, -1n, 2n, -2n, 3n, -3n, 10n, -10n].map((n) => num(n)).concat([num(1n, 2n), num(-1n, 2n), num(1n, 3n)]);
const CANDIDATES: Record<string, Term[]> = {
  N: [0n, 1n, 2n, 3n, 10n].map((n) => num(n)),
  Z: [0n, 1n, -1n, 2n, -2n, 3n, -3n, 10n, -10n].map((n) => num(n)),
  Q: REALS,
  R: REALS,
  C: REALS,
};
const MAX_COMBINATIONS = 2000;

function candidatesFor(set: Term): Term[] | null {
  if (set.t === 'set') return CANDIDATES[set.name];
  // Values are then filtered by the hypotheses, so a superset of candidates is enough.
  if (set.t === 'op' && (set.op === 'setminus' || set.op === 'inter')) return candidatesFor(set.args[0]);
  if (set.t === 'op' && set.op === 'union') {
    const l = candidatesFor(set.args[0]);
    const r = candidatesFor(set.args[1]);
    return l && r ? [...l, ...r] : null;
  }
  if (set.t === 'op' && set.op === 'finite' && set.args.every((a) => a.t === 'num')) return set.args;
  if (set.t === 'op' && ['icc', 'ioo', 'ico', 'ioc'].includes(set.op)) {
    const [a, b] = set.args;
    if (a.t !== 'num' || b.t !== 'num') return null;
    const at = (k: bigint, n: bigint) => num(a.p * b.q * (n - k) + b.p * a.q * k, a.q * b.q * n);
    return [a, b, at(1n, 2n), at(1n, 4n), at(3n, 4n), at(1n, 3n)];
  }
  return null;
}

export function findWitnesses(kb: KB, prop: Term): Witnesses | null {
  const found = searchWitnesses(kb, prop);
  return found?.whenTrue && found.whenFalse ? { whenTrue: found.whenTrue, whenFalse: found.whenFalse } : null;
}

/** The examples found among simple numbers, each way: one of them may be missing. Null if none can be tried. */
export function searchWitnesses(kb: KB, prop: Term): { whenTrue: Map<string, Term> | null; whenFalse: Map<string, Term> | null } | null {
  const isGeneric = (n: string) => kb.symbols.get(n)?.kind === 'generic';
  const involved = new Set([...symbolsOf(prop)].filter(isGeneric));
  if (involved.size === 0) return null;

  // Every hypothesis that mentions an involved object, and the objects it mentions in turn.
  let relevant: Term[] = [];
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

  // Candidate values for each object, taken from its declared set.
  const names = [...involved];
  const pools: Term[][] = [];
  for (const n of names) {
    const decl = relevant.find((h) => h.t === 'op' && h.op === 'in' && h.args[0].t === 'sym' && h.args[0].name === n);
    const pool = decl && decl.t === 'op' ? candidatesFor(decl.args[1]) : null;
    if (!pool) return null; // not a numeric object: we cannot build examples
    pools.push(pool);
  }

  let whenTrue: Map<string, Term> | null = null;
  let whenFalse: Map<string, Term> | null = null;
  const indices = names.map(() => 0);
  for (let count = 0; count < MAX_COMBINATIONS; count++) {
    const values = new Map(names.map((n, i) => [n, pools[i][indices[i]]]));
    const satisfied = relevant.every((h) => decide(replaceSymbols(h, values))?.value === true);
    if (satisfied) {
      const d = decide(replaceSymbols(canonical(prop), values));
      if (d?.value === true && !whenTrue) whenTrue = values;
      if (d?.value === false && !whenFalse) whenFalse = values;
      if (whenTrue && whenFalse) return { whenTrue, whenFalse };
    }
    // next combination (odometer)
    let i = 0;
    while (i < names.length && ++indices[i] === pools[i].length) indices[i++] = 0;
    if (i === names.length) break;
  }
  return { whenTrue, whenFalse };
}
