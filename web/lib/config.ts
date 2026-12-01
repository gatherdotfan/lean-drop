import { address } from '@solana/kit';
import { DEVNET_PROGRAM } from './lean-drop';

/** The cluster the app talks to. Devnet only, for now. */
export const CLUSTER = 'devnet' as const;
export const RPC_URL = process.env.NEXT_PUBLIC_SOLANA_RPC_URL ?? 'https://api.devnet.solana.com';
/** The contract's address on that cluster. */
export const PROGRAM = process.env.NEXT_PUBLIC_LEAN_DROP_PROGRAM ? address(process.env.NEXT_PUBLIC_LEAN_DROP_PROGRAM) : DEVNET_PROGRAM;
/** Where files stored on Arweave are read from. */
export const GATEWAY = 'https://arweave.net';
export const REPOSITORY = 'https://github.com/gatherdotfan/lean-drop';

export const explorer = (kind: 'address' | 'tx', id: string) => `https://explorer.solana.com/${kind}/${id}?cluster=${CLUSTER}`;
