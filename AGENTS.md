# AGENTS.md

Read [README.md](README.md) first. `main` is the readable edition of the proof. Shorter or faster
code is not an improvement if it makes the proof harder to follow.

- Build: `lake exe cache get` (restores Mathlib, Tau Ceti, and the closest compatible release seed),
  then `lake build`.
- Done means: `lake build` passes with no `declaration uses 'sorry'`, `lake build Challenge`
  passes, `python3 scripts/check-axioms.py` passes, and `python3 scripts/leanchecker-sweep.py`
  passes on changed modules (`--modules ...` or `--changed-since ... --allowlist data/leanchecker_allowlist.txt`).

## `src/` layout

- `src/Lib/`: results already in the literature, in math-named subdirectories (upstream style).
  Nothing under `src/Lib/` may import `src/New/`.
- `src/New/`: new proof steps not covered by existing papers, named in upstream style.

## Trust boundary & build pins

- The trust boundary consists of the files:
  - `Challenge.lean`
  - `src/Statements.lean`
  - `comparator.json`
- The trust boundary defines what is proved and what is assumed. Do not modify these files, or add
  or modify any `axiom`, without the maintainer's explicit approval; say so in the PR.
- Do not change `lean-toolchain`, `lake-manifest.json` or the Mathlib/Tau Ceti pins in
  `lakefile.toml` casually: the two pins move together, and any change invalidates every cache.
- `.github/workflows/challenge-files.yml` enforces the trust boundary and build configuration on
  pull requests (including `[[lean_lib]]` definitions, `srcDir`, `lakefile.lean`, and `.lake/`).

## Proof changes

- **Reuse library results.** Prefer results from Mathlib or Tau Ceti over new proofs of the same
  facts. Check that the library result matches, including its hypotheses, and delete the
  duplicated proof. If the library states it differently, keep a short wrapper rather than
  converting the result at each call site.
- **Keep the mathematical steps visible.** Give repeated arguments one named lemma and use it
  throughout. Split long proofs into named, documented lemmas and move explanatory comments with
  the steps they describe. Don't inline a lemma just because it has one caller, or fold named
  `have` steps into a longer proof.
- **Simplify without losing results.** Remove unused declarations. Generalize a lemma when the
  proof is about as easy; update the callers and remove the old lemma. Don't drop conclusions or
  cut an `iff` to one direction just because current callers don't need the rest.
- **Avoid fragile or verbose tactics.** End with `simp` or another flexible tactic when later
  steps would depend on its exact output, or use `simp only` to pin the rewrites. Don't expand
  tactics into long rewrite lists or manual steps for a small speed or line-count gain. Add or
  widen a `seal` only when timing shows it is needed.

## Documentation

- Explain the mathematics in plain language: what a construction does, why a hypothesis matters,
  or the idea behind a non-obvious step. Explain both directions when documenting an `iff`.
  Don't just restate the Lean declaration or add a "used by X and Y" list. If there's nothing
  useful to explain, don't add a docstring.
- Cite literature only after checking the source, with edition and theorem number.

## Pull requests

- Keep each PR to one change. Fixing linter warnings in files you already edit is fine. Fixes for
  wrong docstrings and open issues are welcome.
- Before opening a PR, run `lake exe cache get` and then `lake build`. Don't say it builds or that
  nothing else changed; CI checks the build.
- Follow [Mathlib's title convention](https://leanprover-community.github.io/contribute/commit.html).
  In two or three sentences, say what changed and why it helps the reader. Keep the title and
  description in sync with the diff. Include timings or heartbeats only for speed changes; give the
  numbers that matter, per declaration when possible, and say how you measured them.
- For changes of the same kind in many places, open one PR first and wait for a maintainer to say
  it's wanted before opening the rest.
