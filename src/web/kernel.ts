/*
 * Page side of the kernel: starts the worker, sends cells to run one at a
 * time, supplies Giac on request, and restarts everything when a
 * computation exceeds the time limit (the state is then lost, as when a
 * Jupyter kernel dies).
 */
import type { Described, FromKernel, StatementResult, ToKernel } from './protocol';

declare const __S4M_WORKER_SOURCE__: string;

export type KernelStatus = 'starting' | 'idle' | 'busy' | 'loading-giac';

/** Giac's two pieces, defined by giac.js (loaded on demand, next to index.html). */
interface GiacBundle {
  loader: string;
  wasmBase64: string;
}

export class KernelTimeout extends Error {}

export class Kernel {
  private readonly url = URL.createObjectURL(new Blob([__S4M_WORKER_SOURCE__], { type: 'text/javascript' }));
  private worker!: Worker;
  private nextId = 0;
  private pending = new Map<number, { resolve: (r: StatementResult[]) => void; reject: (e: Error) => void }>();
  private queue: Promise<unknown> = Promise.resolve();
  private timer: ReturnType<typeof setTimeout> | undefined;
  private ready!: Promise<void>;
  private described = new Map<number, (d: Described | null) => void>();

  constructor(
    private readonly timeoutMs: number,
    private readonly onStatus: (s: KernelStatus) => void,
  ) {
    this.start();
  }

  /** Runs the statements of one cell. Cells are queued: one at a time, in order. */
  run(lines: string[]): Promise<StatementResult[]> {
    const job = this.queue.then(() => this.runNow(lines));
    this.queue = job.catch(() => undefined);
    return job;
  }

  /**
   * What the kernel knows, for the completion: outside the queue of cells, and
   * given up (null) if the kernel does not answer quickly (busy with a cell).
   */
  describe(expr?: string, waitMs = 400): Promise<Described | null> {
    const id = ++this.nextId;
    return new Promise((resolve) => {
      const timer = setTimeout(() => {
        this.described.delete(id);
        resolve(null);
      }, waitMs);
      this.described.set(id, (d) => {
        clearTimeout(timer);
        resolve(d);
      });
      this.send({ type: 'describe', id, expr });
    });
  }

  /** Fresh engine: every declaration and hypothesis is forgotten. */
  restart(): void {
    clearTimeout(this.timer);
    this.worker.terminate();
    for (const p of this.pending.values()) p.reject(new Error('Kernel restarted'));
    this.pending.clear();
    this.queue = Promise.resolve();
    this.start();
  }

  private start(): void {
    this.onStatus('starting');
    this.worker = new Worker(this.url);
    this.ready = new Promise((resolve) => {
      this.worker.onmessage = (e: MessageEvent<FromKernel>) => {
        if (e.data.type === 'ready') {
          this.onStatus('idle');
          resolve();
        } else this.onMessage(e.data);
      };
    });
    this.worker.onerror = (e) => {
      e.preventDefault();
      console.error('[S4M kernel]', e.message);
    };
  }

  private async runNow(lines: string[]): Promise<StatementResult[]> {
    await this.ready;
    const id = ++this.nextId;
    this.onStatus('busy');
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.armTimer(id);
      this.send({ type: 'run', id, lines });
    });
  }

  private armTimer(id: number): void {
    clearTimeout(this.timer);
    this.timer = setTimeout(() => {
      const p = this.pending.get(id);
      this.pending.delete(id);
      this.restart();
      p?.reject(new KernelTimeout(`Computation took more than ${this.timeoutMs / 1000} s: the kernel was restarted and its state is lost.`));
    }, this.timeoutMs);
  }

  private onMessage(m: FromKernel): void {
    switch (m.type) {
      case 'result': {
        clearTimeout(this.timer);
        const p = this.pending.get(m.id);
        this.pending.delete(m.id);
        this.onStatus('idle');
        p?.resolve(m.results);
        break;
      }
      case 'need-giac':
        void this.supplyGiac();
        break;
      case 'described': {
        const done = this.described.get(m.id);
        this.described.delete(m.id);
        done?.({ objects: m.objects, kind: m.kind });
        break;
      }
    }
  }

  private async supplyGiac(): Promise<void> {
    this.onStatus('loading-giac');
    clearTimeout(this.timer); // loading Giac does not count against the computation's time
    try {
      const bundle = await loadGiacBundle();
      const bytes = base64ToBytes(bundle.wasmBase64);
      this.send({ type: 'giac-data', loader: bundle.loader, wasm: bytes.buffer as ArrayBuffer }, [bytes.buffer as ArrayBuffer]);
    } catch (e) {
      this.send({ type: 'giac-unavailable', reason: (e as Error).message });
    }
    this.onStatus('busy');
    const current = [...this.pending.keys()].pop();
    if (current !== undefined) this.armTimer(current);
  }

  private send(m: ToKernel, transfer: Transferable[] = []): void {
    this.worker.postMessage(m, transfer);
  }
}

let giacBundle: Promise<GiacBundle> | null = null;

/** Loads giac.js with a <script> tag: allowed under file://, unlike fetch(). */
function loadGiacBundle(): Promise<GiacBundle> {
  const g = globalThis as { S4M_GIAC?: GiacBundle };
  if (g.S4M_GIAC) return Promise.resolve(g.S4M_GIAC);
  giacBundle ??= new Promise((resolve, reject) => {
    const script = document.createElement('script');
    script.src = 'giac.js';
    script.onload = () => (g.S4M_GIAC ? resolve(g.S4M_GIAC) : reject(new Error('giac.js did not define Giac')));
    script.onerror = () => {
      giacBundle = null;
      reject(new Error('giac.js not found: it must sit next to index.html'));
    };
    document.head.append(script);
  });
  return giacBundle;
}

function base64ToBytes(b64: string): Uint8Array {
  const bin = atob(b64);
  const bytes = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
  return bytes;
}
