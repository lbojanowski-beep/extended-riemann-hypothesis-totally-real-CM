# Extended Riemann Hypothesis for Dedekind zeta functions of totally real and CM fields

[![CI](https://github.com/liubaiying101/extended-riemann-hypothesis-totally-real-CM/actions/workflows/ci.yml/badge.svg)](https://github.com/liubaiying101/extended-riemann-hypothesis-totally-real-CM/actions/workflows/ci.yml)

A Lean 4 formalization of the Extended Riemann Hypothesis for the Dedekind zeta functions
`ζ_F(s)` of all **totally real** number fields `F` and all **CM** number fields `E`, built with
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti). Developed in collaboration with Joseph Richey (https://github.com/josephlr).

## Target theorems

| Theorem (`src/Main.lean`) | Statement (`src/Statements.lean`) |
|---|---|
| `totallyReal_dedekindZeta_zerosOnLine` | `TotallyRealDedekindZetaZerosOnLine`: for every totally real number field `F`, every zero of `ζ_F(s)` with `Re s > 0` has `Re s = 1/2`. |
| `cm_dedekindZeta_zerosOnLine` | `CMDedekindZetaZerosOnLine`: same, for every CM number field `E`. |

Beyond `propext`, `Quot.sound` and `Classical.choice`, the proof uses exactly two external
literature axioms (not yet formalized), both in `src/Lib/Unformalized.lean`:

- `Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary`:
  - Brumer's conjecture over `ℤ` on the `2`-primary part for CM `2`-extensions `H / F`, unramified outside `2`.
    - Namely, the Stickelberger element `Θ_{S,{q}}` annihilates every class of `2`-power order in `Cl(H)`.
  - This is a corollary (via Chebotarev) of:
    - *The Brumer–Stark conjecture over ℤ* by Samit Dasgupta, Mahesh Kakde, Jesse Silliman, Jiuya Wang
    - Theorem 1.1, eq. (3)
    - [arXiv:2310.16399v1](https://arxiv.org/abs/2310.16399v1)
- `Lib.Unformalized.stickelberger_mem_fittingIdeal`:
  - *On the Brumer–Stark conjecture* by Samit Dasgupta, Mahesh Kakde
  - Theorem 1.3, eq. (6)
  - [*Annals of Mathematics* 197 (2023), 289–388](https://doi.org/10.4007/annals.2023.197.1.5)

The entire trust boundary depends only on Mathlib, as:
- the objects in the above axioms are defined in `src/Lib/BrumerStark/AxiomDefs.lean`
- `src/Lib/BrumerStark/AxiomDefs.lean` only imports Mathlib.
- `src/Lib/Unformalized.lean` only imports `src/Lib/BrumerStark/AxiomDefs.lean` and Mathlib.

## Provenance

- **Alpöge / Sernau / [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)**:
  `U(n)` theta-lift, formal-group and determinant-covolume engine.
- **Baiying Liu, [*On the Generalized Riemann Hypothesis for Totally Real and CM Fields*](https://github.com/liubaiying101/On-the-Generalized-Riemann-Hypothesis-for-Totally-Real-and-CM-Fields)**: reduction to totally
  real / CM (Aramata–Brauer, Galois-CM enlargement + Kronecker–Weber tower, Seysen reduction,
  effective split-prime counting, Mellin/Landau endgame).
- **[AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real), Dasgupta–Kakde,
  DKSW**: odd class-group bounds from Strong Brumer–Stark (odd ℓ, Dasgupta–Kakde Theorem 1.3) and
  Brumer's conjecture over `ℤ` on the `2`-primary part of `Cl(H)` for `2`-extensions unramified
  outside `2` (ℓ = 2, corollary of DKSW
  `arXiv:2310.16399v1` Theorem 1.1, eq. (3)), replacing Liu's §10 Wiles–Kolyvagin/Rubin route.
- **Formalization simplifications**: elementary Q ≥ x⁴ large sieve (not Heath-Brown 1995),
  fixed-field Lagarias–Odlyzko PIT (not Siegel–Walfisz), relative-different discriminant
  (bypasses §19), direct Deligne–Ribet + Tau Ceti class-group bridge.

## Quickstart

Needs [elan](https://github.com/leanprover/elan), git, Python ≥ 3.11 and curl ≥ 7.71; no
credentials.

```sh
git clone https://github.com/liubaiying101/extended-riemann-hypothesis-totally-real-CM
cd extended-riemann-hypothesis-totally-real-CM
lake exe cache get   # Mathlib, then Tau Ceti, then the community riemann-hypothesis cache
lake build
```

Run `lake exe cache get` before editing `src`, `lakefile.toml`, `lake-manifest.json` or
`lean-toolchain`: the project cache is looked up by those inputs as committed at `HEAD`.

## Verification

- `Challenge.lean` imports only `src/Statements.lean` (which imports only Mathlib) and states the
  theorems with `sorry`; `src/Main.lean` proves them. `comparator.json` names the two modules, the
  theorems and the permitted axioms for
  [Comparator](https://github.com/leanprover/comparator), which checks that both sides state the
  same propositions, that only permitted axioms are used, and that Lean's kernel and nanoda accept
  the proof. `Challenge.lean`, `src/Statements.lean`, `src/Lib/Unformalized.lean`,
  `src/Lib/BrumerStark/AxiomDefs.lean` and `comparator.json` define what is proved and what is
  assumed. These files are the trust boundary: review every change to them.
- `python3 scripts/check-axioms.py` (after `lake build` and `lake build Challenge`) checks, from
  `comparator.json` alone, that each theorem is a theorem in both modules' Lean environments and
  depends only on permitted axioms.
- CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs on every push to `main`, every
  pull request and on demand, on a standard `ubuntu-latest` runner with no secrets: it restores
  the Mathlib and Tau Ceti caches, then this repository's `.lake/build` from the Actions cache (or,
  if there is none yet, the community cache, see Build cache below), runs `lake build`, fails on any `sorry`,
  builds `Challenge`, and runs `scripts/check-axioms.py`. It saves `.lake/build` whenever the run
  compiled something, even after a failed or timed-out build, so that the next run resumes. Limits: 4 vCPU, 16 GB RAM, 6 h per job,
  10 GB of Actions cache per repository (oldest entries evicted first;
  [`.github/workflows/cleanup-pr-cache.yml`](.github/workflows/cleanup-pr-cache.yml) deletes a PR's
  Actions caches when the PR closes). A cold build of ~800
  modules takes 1–2 h there; a tree twice that size with most modules changed may need a rerun.

## Layout

- `src/Lib`: background results (known in the literature) that Mathlib lacks; imports nothing from
  `src/New`.
- `src/Lib/Unformalized.lean`: the unformalized external axioms (cited above), and nothing else.
- `src/New`: the argument itself.
- `src/Statements.lean`, `src/Main.lean`, `Challenge.lean`, `comparator.json`: statements, proofs,
  and the Comparator configuration (see above).
- `scripts/`: cache tools (`Cache.lean`, `lake-cache-get.sh`, `tauceti-cache-get.py`,
  `ci-cache-get.py`, `fetch-artifacts.py`, `cache-baseline.json`) and checks (`check-axioms.py`,
  `PrintAxioms.lean`).

Upstream's reading guide, file index, results index and checked references (`GUIDE.md`,
`CONTENTS.md`, `INDEX.md`, `REFERENCES.md`) describe the upstream tree and are not kept here; see
them in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis).

## Build cache

`lake exe cache get` (`scripts/Cache.lean` → `scripts/lake-cache-get.sh`) restores three public,
read-only caches. **A cache verifies nothing**: to check the proof, build from source without it.

1. **Mathlib**: `lake exe mathlib/cache get` (also usable on its own).
2. **Tau Ceti**: `scripts/tauceti-cache-get.py` checks that Tau Ceti's manifest pins the same
   Mathlib commit as ours (the two pins in `lakefile.toml` must move together) and that
   `src/Statements.lean`, `src/Main.lean` and `Challenge.lean` import no Tau Ceti module, then
   fetches Tau Ceti's mappings (~135 MB once) from its public cache (`tauceti-public` in
   `lakefile.toml`) and the oleans of exactly the Tau Ceti modules imported under `src`. After
   adding or changing Tau Ceti imports (committed or not), fetch them with
   `LAKE_CACHE_DIR="$PWD/.lake/cache" python3 scripts/tauceti-cache-get.py`.
3. **Community riemann-hypothesis**: `scripts/ci-cache-get.py` looks up the record that
   `leanprover-community/riemann-hypothesis` CI published on `rh-cache.taucetiproject.org` for
   the exact inputs (Git tree of `src`, SHA-256 of `lakefile.toml` and `lake-manifest.json`,
   toolchain), downloads its artifacts with SHA-256 checks (`scripts/fetch-artifacts.py`),
   unpacks them with `leantar`, and requires `lake build --no-build` to succeed. For a tree that
   upstream never built (anything with changes in `src`), it automatically restores a
   **baseline** instead (`--baseline HEAD`): the nearest of up to 200 first-parent ancestors of
   `HEAD` with a record, else the inputs pinned in `scripts/cache-baseline.json` (upstream `main`
   at `c22e15e`); `lake build` then compiles only what changed. Only candidates with the same
   `lean-toolchain` and `lake-manifest.json` qualify; with none, it exits 3 and `lake build`
   compiles everything.

This repository publishes nothing to those caches. Modules new or changed here are cached only for
CI, in the GitHub Actions cache (see Verification above); locally, Lake compiles them once.

## Credits, notices, and license

This repository is licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)). The
notices below reproduce the attribution notices of the upstream `NOTICE` file
(Apache-2.0 §4(d)).

- **GRH: a Lean 4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (readable
  edition).** Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. It is
  a rewriting of Levent Alpöge's Lean proof; `src/Statements.lean` and the names and types of its
  five theorems in `src/Main.lean` were taken from that proof unchanged, and `lakefile.toml` is
  adapted from it. It is maintained by the contributors of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/graphs/contributors).
- **Dependencies** (not included; fetched by Lake at the revisions pinned in
  `lake-manifest.json`): Lean 4 (https://github.com/leanprover/lean4) and Mathlib
  (https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0;
  Mathlib's dependencies batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
  plausible under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT
  License (Copyright (c) 2021 mhuisi); and Tau Ceti (https://github.com/TauCetiProject/TauCeti),
  under the Apache License, Version 2.0.
- **Mathlib adaptations.** Some inherited declarations, or parts of their proofs, adapt
  definitions, statements and proofs from Mathlib, with changes (copyright the Mathlib authors,
  Apache License, Version 2.0); they are listed, with the Mathlib files' copyright notices, in
  [`ATTRIBUTION.md` of leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/blob/c22e15ed57763ccccdcbe488507dd02e553ca58c/ATTRIBUTION.md).
