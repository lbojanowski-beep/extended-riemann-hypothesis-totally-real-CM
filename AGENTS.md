# AGENTS.md

Read [README.md](README.md) first.

- Build: `lake exe cache get` (restores the upstream baseline if `src` changed), then
  `lake build`.
- Done means: `lake build` passes with no `declaration uses 'sorry'`, `lake build Challenge`
  passes, and `python3 scripts/check-axioms.py` passes.

## `src/` layout

- `src/Lib/`: results already in the literature, in math-named subdirectories (upstream style).
  Nothing under `src/Lib/` may import `src/New/`.
- `src/Lib/Unformalized.lean`: the only file allowed to declare an `axiom`, and only for
  unformalized statements from the literature, each cited with edition and theorem number.
- `src/New/`: new proof steps not covered by existing papers, named in upstream style.

## Rules

- The trust boundary consists of the files:
  - `Challenge.lean`
  - `src/Statements.lean`
  - `src/Lib/Unformalized.lean`
  - `src/Lib/BrumerStark/AxiomDefs.lean`
  - `comparator.json`
- The trust boundary defines what is proved and what is assumed. Do not modify these files, or add
  or modify any `axiom`, without the maintainer's explicit approval; say so in the PR.
- Do not change `lean-toolchain`, `lake-manifest.json` or the Mathlib/Tau Ceti pins in
  `lakefile.toml` casually: the two pins move together, and any change invalidates every cache.
- Prefer results from Mathlib or Tau Ceti over new proofs of the same facts. Cite literature only
  after checking the source, with edition and theorem number.
- Keep each pull request to one change, with a title following
  [Mathlib's convention](https://leanprover-community.github.io/contribute/commit.html).
