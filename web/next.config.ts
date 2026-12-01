import type { NextConfig } from 'next';

const config: NextConfig = {
  reactStrictMode: true,
  // no generated notes for coding agents in the repository
  agentRules: false,
};

export default config;
