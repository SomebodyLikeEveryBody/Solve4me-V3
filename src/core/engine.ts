/*
 * Executes S4M statements one by one, top to bottom, like a script.
 * Each statement is atomic: if it fails, the context is left unchanged.
 */
import { factorOver } from '../cas/giac';
import { parseStatement, type Statement } from '../syntax/parse';
import { KB, type Proof } from './kb';
import { assertFact, Contradiction, decideProp, makeTheorem, type Answer } from './prover';
import { canonical, key, op, replaceSymbols, show, sym, symbolsOf, type Term } from './terms';

export class S4MError extends Error {}

export class Engine {
  readonly kb = new KB();
  private line = 0;

  /** Loads a theorem base written in S4M syntax (trusted, not admitted). */
  loadTheorems(source: string): void {
    for (const raw of source.split('\n')) {
      const st = parseStatement(raw);
      if (st.kind === 'empty') continue;
      if (st.kind !== 'theorem') throw new Error(`Base de théorèmes : seule « Theorem » est permise (${raw})`);
      this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, false));
    }
  }

  /** Runs one line; returns the text to print. Throws S4MError for user errors. */
  async run(source: string): Promise<string> {
    const st = parseStatement(source);
    if (st.kind === 'empty') return '';
    this.line++;
    const snapshot = this.kb.clone();
    try {
      return await this.execute(st);
    } catch (e) {
      this.kb.restore(snapshot); // atomicity
      if (e instanceof Contradiction) throw new S4MError(explainContradiction(e));
      if (e instanceof Error) throw new S4MError(e.message);
      throw e;
    }
  }

  private async execute(st: Statement): Promise<string> {
    switch (st.kind) {
      case 'let-in': {
        for (const n of st.names) this.declare(n, 'generic', null, null);
        this.checkDeclared(st.set);
        for (const n of st.names) this.hypothesis(op('in', sym(n), st.set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          this.hypothesis(st.cond);
        }
        return '';
      }
      case 'let-sort':
        this.declare(st.name, 'generic', st.sort, null);
        return '';
      case 'let-def':
        this.checkDeclared(st.value);
        this.declare(st.name, 'defined', null, st.value);
        return '';
      case 'assume':
        this.checkDeclared(st.prop);
        this.hypothesis(st.prop);
        return '';
      case 'theorem':
        this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, true));
        return `Théorème ${st.name} admis (non démontré).`;
      case 'unset':
        return this.unset(st.name);
      case 'query': {
        const a = this.decide(st.prop);
        return formatAnswer(a);
      }
      case 'why': {
        const a = this.decide(st.prop);
        // Show the question as the user wrote it (x > 0, not the internal 0 < x).
        if (a.proof && key(a.proof.prop) === key(canonical(st.prop))) a.proof = { ...a.proof, prop: st.prop };
        return explain(a);
      }
      case 'factor':
        if (st.field !== 'Q' && st.field !== 'R' && st.field !== 'C') throw new S4MError('factor : corps ℚ, ℝ ou ℂ attendu');
        return factorOver(st.expr, st.field);
      case 'empty':
        return '';
    }
  }

  // ---------------------------------------------------------------- helpers

  private declare(name: string, kind: 'generic' | 'defined', sort: string | null, value: Term | null): void {
    const prev = this.kb.symbols.get(name);
    if (prev) throw new S4MError(`${name} est déjà déclaré (ligne ${prev.line})`);
    this.kb.symbols.set(name, { name, kind, sort, value, line: this.line });
  }

  private checkDeclared(t: Term): void {
    for (const n of symbolsOf(t)) {
      if (!this.kb.symbols.has(n)) throw new S4MError(`${n} n'est pas déclaré`);
    }
  }

  private expandDefinitions(t: Term): Term {
    const values = new Map<string, Term>();
    for (const s of this.kb.symbols.values()) if (s.kind === 'defined' && s.value) values.set(s.name, s.value);
    return values.size ? replaceSymbols(t, values) : t;
  }

  private hypothesis(prop: Term): void {
    const p = this.expandDefinitions(prop);
    this.kb.hyps.push({ prop: p, line: this.line });
    assertFact(this.kb, p, { prop: p, kind: 'hyp', label: `hypothèse, ligne ${this.line}`, children: [] });
  }

  private decide(prop: Term): Answer {
    this.checkDeclared(prop);
    return decideProp(this.kb, this.expandDefinitions(prop));
  }

  private unset(name: string): string {
    if (!this.kb.symbols.has(name)) throw new S4MError(`${name} n'est pas déclaré`);
    // Cascade: every object whose declaration or hypotheses mention a removed one.
    const removed = new Set([name]);
    for (let changed = true; changed; ) {
      changed = false;
      for (const h of this.kb.hyps) {
        const syms = [...symbolsOf(h.prop)];
        if (syms.some((s) => removed.has(s))) {
          for (const s of syms) if (!removed.has(s) && this.kb.symbols.get(s)?.kind === 'generic' && this.declaredAfter(s, name)) {
            removed.add(s);
            changed = true;
          }
        }
      }
    }
    const mentions = (t: Term) => [...symbolsOf(t)].some((s) => removed.has(s));
    for (const n of removed) this.kb.symbols.delete(n);
    this.kb.hyps = this.kb.hyps.filter((h) => !mentions(h.prop));
    for (const [k, f] of this.kb.facts) if (mentions(f.prop) || proofMentions(f.proof, mentions)) this.kb.facts.delete(k);
    return `Supprimé : ${[...removed].join(', ')}`;
  }

  private declaredAfter(s: string, root: string): boolean {
    return (this.kb.symbols.get(s)?.line ?? 0) >= (this.kb.symbols.get(root)?.line ?? 0);
  }
}

function proofMentions(p: Proof, mentions: (t: Term) => boolean): boolean {
  return mentions(p.prop) || p.children.some((c) => proofMentions(c, mentions));
}

// ------------------------------------------------------------------ output

function formatAnswer(a: Answer): string {
  if (a.value === 'Independent' && a.witnesses) {
    const fmt = (m: Map<string, Term>) => [...m].map(([k, v]) => `${k} = ${show(v)}`).join(', ');
    return `Independent — vrai pour ${fmt(a.witnesses.whenTrue)}, faux pour ${fmt(a.witnesses.whenFalse)}`;
  }
  return a.value;
}

function explain(a: Answer): string {
  if (a.proof) return `${a.value}\n${renderProof(a.proof)}`;
  if (a.refutation) {
    const c = a.refutation;
    return `${a.value}, par l'absurde : en le supposant, on obtient ${show(c.fact.prop)}, ${c.reason}.\n${renderProof(c.fact.proof)}`;
  }
  if (a.value === 'Independent') return `${formatAnswer(a)}\nLes hypothèses ne suffisent pas à trancher.`;
  return `${a.value}\nNi preuve ni réfutation trouvée avec les théorèmes disponibles.`;
}

function explainContradiction(c: Contradiction): string {
  return `Contradiction : ${show(c.fact.prop)}, ${c.reason}. Rien n'a été ajouté au contexte.\n${renderProof(c.fact.proof)}`;
}

const KIND_LABEL: Record<Proof['kind'], (p: Proof) => string> = {
  hyp: (p) => p.label,
  thm: (p) => `théorème ${p.label}`,
  admitted: (p) => `théorème ${p.label} — ADMIS`,
  decider: (p) => p.label,
  absurd: (p) => p.label,
};

export function renderProof(p: Proof, prefix = '', last = true, root = true): string {
  const head = root ? '' : `${prefix}${last ? '└─ ' : '├─ '}`;
  const line = `${head}${show(p.prop)}   [${KIND_LABEL[p.kind](p)}]`;
  const childPrefix = root ? '' : prefix + (last ? '   ' : '│  ');
  return [line, ...p.children.map((c, i) => renderProof(c, childPrefix, i === p.children.length - 1, false))].join('\n');
}
