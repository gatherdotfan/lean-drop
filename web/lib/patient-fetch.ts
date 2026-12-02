/**
 * Solana's public devnet server turns requests away with HTTP 429 when it is busy, which a person
 * clicking through a drop meets within a few mints. This has the browser wait and ask again, up to
 * five times over about fifteen seconds, for requests to the app's RPC server only.
 *
 * Asking again is safe for every request the app makes: reads change nothing, and sending a signed
 * transaction a second time sends the same transaction, with the same signature, which the cluster
 * takes at most once.
 */
const WAITS_MS = [500, 1000, 2000, 4000, 8000];

export function waitOutBusyServer(rpcUrl: string) {
  if (typeof window === 'undefined') return;
  const w = window as typeof window & { __patientFetch?: boolean };
  if (w.__patientFetch) return;
  w.__patientFetch = true;
  const plain = window.fetch.bind(window);
  const target = new URL(rpcUrl, window.location.href).href;
  window.fetch = async (input: RequestInfo | URL, init?: RequestInit) => {
    const url = typeof input === 'string' ? input : input instanceof URL ? input.href : input.url;
    // only the RPC server, and only requests whose body can be sent again (the transport's are strings)
    if (new URL(url, window.location.href).href !== target || (init?.body !== undefined && typeof init.body !== 'string')) {
      return plain(input, init);
    }
    for (let i = 0; ; i++) {
      const response = await plain(input, init);
      if (response.status !== 429 || i >= WAITS_MS.length) return response;
      const said = Number(response.headers.get('retry-after'));
      const wait = Number.isFinite(said) && said > 0 ? Math.min(said * 1000, 10_000) : WAITS_MS[i];
      await new Promise((r) => setTimeout(r, wait));
    }
  };
}
