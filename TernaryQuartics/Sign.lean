import TernaryQuartics.Polar

/-!
# Normalizing the sign of a square section

Lemma 6.5 and the proof of Theorem 1.6. Negation normalizes the outer square case. It also
preserves length by negating the scalar coefficients.
-/

noncomputable section
namespace TernaryQuartics

def Polar.neg (T : Polar) : Polar where
  val a b c d := -T.val a b c d
  add₁ := by
    intros
    rw [T.add₁, neg_add]
  smul₁ := by
    intros
    rw [T.smul₁, mul_neg]
  swap₁ := by
    intros
    rw [T.swap₁]
  swap₂ := by
    intros
    rw [T.swap₂]
  swap₃ := by
    intros
    rw [T.swap₃]

theorem Polar.of_neg {T : Polar} {n : ℕ} (h : HasLength T.neg.form n) :
    HasLength T.form n := by
  obtain ⟨c,a,hc⟩ := h
  refine ⟨fun i => -c i,a,?_⟩
  intro x
  simp only [neg_mul, Finset.sum_neg_distrib, ← hc, Polar.form, Polar.neg, neg_neg]

end TernaryQuartics
