/-
  Erdős Problem 214 — Challenge (Palomar-style package).
  Definitions/statements copied from formal-conjectures
  `FormalConjectures/ErdosProblems/214.lean` (main 9c07ad10, fetched
  2026-12-11), where they are still `sorry`. `erdos_214` carries a
  formal_proof link there; `variants.juhasz` has no link. Full Palomar
  scan 2026-12-11 (2,580 entries): no entry for problem 214.
  Classical formalization/port — not new mathematics.
-/
import Mathlib

open scoped Congruent EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos214

/-- The four vertices of a unit square. -/
def unitSquare : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$ℝ^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Any unit-distance-avoiding colouring contains a congruent red copy of every set of `n`
points. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- The largest integer `k` such that any unit-distance-avoiding colouring contains a congruent
red copy of every set of `k` points. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

theorem erdos_214 :
    ∀ S : Set ℝ², UnitDistanceAvoiding S →
      ∃ p : Fin 4 → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ unitSquare) := by
  sorry

theorem erdos_214.variants.juhasz : HasRedCopies 4 := by
  sorry

end Erdos214
