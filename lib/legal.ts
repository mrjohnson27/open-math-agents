/**
 * What the pages /privacy and /terms cannot read from the code, because only the owner can say it. null: the pages say
 * nothing about it (never a made-up answer). Tests: tests/legal.test.mjs.
 */
export const LEGAL: {
  /** The day the text last changed, shown on both pages. */
  updated: string;
  /** Where privacy requests go. null: the repository's public issues, the only contact the site had before. */
  email: string | null;
  /** Who answers for the site in law, with the address the law asks for. null: only what /about says. */
  operator: string | null;
  /** The youngest age for an account, in years. */
  minAge: number | null;
  /** The law of the terms and its courts, one sentence. */
  law: string | null;
} = { updated: "30 December 2026", email: null, operator: null, minAge: null, law: null };
