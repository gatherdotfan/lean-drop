'use client';

import type { ReactNode } from 'react';
import { createClient } from '@solana/kit';
import { solanaRpc } from '@solana/kit-plugin-rpc';
import { walletSigner } from '@solana/kit-plugin-wallet';
import { ClientProvider } from '@solana/react';
import { RPC_URL } from '@/lib/config';
import { waitOutBusyServer } from '@/lib/patient-fetch';

waitOutBusyServer(RPC_URL);

// One client for the whole app. The connected wallet pays and signs. Version 0 transactions:
// every wallet signs them, and nothing here needs more room.
export const client = createClient()
  .use(walletSigner({ chain: 'solana:devnet' }))
  .use(solanaRpc({ rpcUrl: RPC_URL, transactionConfig: { version: 0 } }));

export type AppClient = Awaited<typeof client>;

export function Providers({ children }: { children: ReactNode }) {
  return <ClientProvider client={client}>{children}</ClientProvider>;
}
