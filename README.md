# Erdős Problem 214 — Juhász four-point theorem

Unconditional classical formalization (port + bridge), Palomar-style
package. **Not novel mathematics, not a novel resolution, not conditional.**

Theorems (exact formal-conjectures statements, main `9c07ad10`):
- `Erdos214.erdos_214` — red unit square in any unit-distance-avoiding colouring
- `Erdos214.erdos_214.variants.juhasz` — `HasRedCopies 4` (any 4-point configuration)

Juhász (1979). Lean proof by Aristotle / Wouter van Doorn, ported in
`Solution/Port.lean` (plby/lean-proofs `src/latest`, Lean/Mathlib v4.33.0;
source repo has no license file — original authors retain all rights).
Bridge in `Solution.lean`. No Palomar entry for 214 in the full registry
scan of 2026-12-11 (2,580 entries). Palomar submission is Sven's click.

Not claimed: `egmrss`, `juhasz_twelve_points`, `csizmadia_toth`, `bounds`.
