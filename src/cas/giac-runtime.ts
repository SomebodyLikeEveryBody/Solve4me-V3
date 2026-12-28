/*
 * Giac runtime, independent of the environment (Node, browser, worker).
 *
 * Giac itself is two pieces: a WebAssembly binary and its JS loader
 * (dist/giac/giac.cjs, prepared by scripts/prepare-giac.mjs). How those two
 * pieces are obtained depends on the environment, so it is delegated to a
 * provider: src/cas/giac-node.ts for the console, src/web/worker.ts for the
 * browser.
 */

export type GiacEval = (cmd: string) => string;
export type GiacProvider = () => Promise<GiacEval>;

let provider: GiacProvider | null = null;
let instance: Promise<GiacEval> | null = null;

/** Chooses how Giac is loaded. Must be called before the first computation. */
export function setGiacProvider(p: GiacProvider): void {
  provider = p;
  instance = null;
}

/** The running Giac, loaded on first use. */
export function giac(): Promise<GiacEval> {
  if (!provider) return Promise.reject(new Error('Giac is not available in this environment'));
  instance ??= provider().catch((e) => {
    instance = null; // a failed load can be retried later
    throw e;
  });
  return instance;
}

/**
 * Starts Giac from its two pieces.
 * @param wasm      the content of giac.wasm
 * @param runLoader executes giac.cjs (require() under Node, eval in a worker)
 */
export function startGiac(wasm: Uint8Array, runLoader: () => void): Promise<GiacEval> {
  return new Promise((resolve) => {
    const g = globalThis as Record<string, unknown>;
    // Giac's loader was written for a web page and touches window/document.
    // Minimal stand-ins, only where they do not exist (Node, workers).
    g.window ??= globalThis;
    g.self ??= globalThis; // referenced on some code paths (warnings); exists in browsers and workers
    g.innerWidth ??= 800;
    g.innerHeight ??= 600;
    g.document ??= {
      getElementById: () => null,
      createElement: () => ({ getContext: () => null, style: {} }),
      addEventListener() {},
      body: { appendChild() {} },
    };
    const module = {
      wasmBinary: wasm, // given directly: no fetch(), which file:// forbids
      print() {},
      printErr() {},
      onRuntimeInitialized() {
        const ccall = (module as unknown as { ccall: (...a: unknown[]) => string }).ccall;
        resolve((cmd) => ccall('caseval', 'string', ['string'], [cmd]));
      },
    };
    g.__giacModule = module; // read by the patched loader (see scripts/prepare-giac.mjs)
    runLoader();
  });
}
