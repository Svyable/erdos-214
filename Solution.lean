/-
  Erdős Problem 214 — Solution. Juhász (1979): any unit-distance-avoiding
  colouring contains a red congruent copy of any 4-point configuration;
  in particular a unit square. Lean formalization by Aristotle /
  Wouter van Doorn, ported in Solution/Port.lean (plby/lean-proofs,
  src/latest, v4.33.0) with attribution; bridge below converts the
  ported red/blue colouring form to the formal-conjectures set form.
  Classical formalization/port — not new mathematics, not conditional.
  Not claimed: egmrss / juhasz_twelve_points / csizmadia_toth / bounds
  (the port's 12-point result is in isometry-image form; converting
  Congruent to an affine isometry is not done here).
-/
import Solution.Port

open scoped Congruent EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos214
def unitSquare : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

lemma red_copy (S : Set ℝ²) (hS : UnitDistanceAvoiding S) (K : Fin 4 → ℝ²) :
    ∃ p : Fin 4 → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K) := by
  classical
  let c : ℝ² → Erdos214Port.Color := fun P => if P ∈ S then .Blue else .Red
  have h_blue : ∀ P Q, dist P Q = 1 →
      ¬ (c P = Erdos214Port.Color.Blue ∧ c Q = Erdos214Port.Color.Blue) := by
    intro P Q hdist ⟨hP, hQ⟩
    have hPS : P ∈ S := by by_contra h; simp [c, h] at hP
    have hQS : Q ∈ S := by by_contra h; simp [c, h] at hQ
    exact hS P hPS Q hQS hdist
  obtain ⟨p, hcong, hred⟩ := Erdos214Port.erdos_214 c K h_blue
  refine ⟨p, fun i => ?_, hcong.symm⟩
  have hi := hred i
  by_contra hmem
  have hmemS : p i ∈ S := by simpa using hmem
  simp [c, hmemS] at hi

theorem erdos_214 :
    ∀ S : Set ℝ², UnitDistanceAvoiding S →
      ∃ p : Fin 4 → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ unitSquare) :=
  fun S hS => red_copy S hS unitSquare

theorem erdos_214.variants.juhasz : HasRedCopies 4 :=
  fun S hS K _ => red_copy S hS K
end Erdos214

#print axioms Erdos214.erdos_214
#print axioms Erdos214.erdos_214.variants.juhasz
