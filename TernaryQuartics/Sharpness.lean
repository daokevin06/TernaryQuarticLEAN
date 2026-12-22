import TernaryQuartics.Polar
import TernaryQuartics.Lower
import TernaryQuartics.Triangle

/-!
# Attainment of the bound

Proposition 3.2 supplies the witness for Theorem 1.2. Its seven-term decomposition is
independent of the general upper bound.
-/

noncomputable section
namespace TernaryQuartics

private def q (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1 - x 2 * y 2

/-- The three pairings in the polarization of W in the proof of Proposition 3.2. -/
def witnessPolar : Polar where
  val a b c d := (q a b * q c d + q a c * q b d + q a d * q b c) / 3
  add₁ := by
    intros
    simp only [q, Pi.add_apply]
    ring
  smul₁ := by
    intros
    simp only [q, Pi.smul_apply, smul_eq_mul]
    ring
  swap₁ := by
    intros
    unfold q
    ring
  swap₂ := by
    intros
    unfold q
    ring
  swap₃ := by
    intros
    unfold q
    ring

/-- Proposition 3.2. The symmetric polarization has diagonal W. -/
theorem witness_quartic : IsQuartic witness := by
  refine ⟨witnessPolar, ?_⟩
  funext x
  change (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2)^2 =
    (q x x * q x x + q x x * q x x + q x x * q x x) / 3
  unfold q
  ring

/-- Proposition 3.2. Use equation (2.3) with s = 2 and t = 1/2. -/
theorem witness_seven : HasLength witness 7 := by
  have h := square_diagonal ![1,0,0] ![0,1,0] ![0,0,1] 1 (-1)
  unfold witness
  simpa [lin, sub_eq_add_neg, Matrix.cons_val_two] using h

/-- Proposition 3.2 for every natural n, including zero. -/
theorem witness_exact (n : ℕ) : HasLength witness n ↔ 7 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact witness_not_six (h.mono (by omega))
  · exact witness_seven.mono

/-- Theorem 1.2. Proposition 3.2 gives a quartic of rank exactly seven. -/
theorem sharpness :
    ∃ F : V → ℝ, IsQuartic F ∧ HasLength F 7 ∧ ¬ HasLength F 6 :=
  ⟨witness, witness_quartic, witness_seven, witness_not_six⟩

end TernaryQuartics
