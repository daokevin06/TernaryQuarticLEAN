import TernaryQuartics.Choice
import TernaryQuartics.Regular
import TernaryQuartics.Sections
import TernaryQuartics.SpinContinuous
import TernaryQuartics.SpinZeros
import TernaryQuartics.Topology

/-!
# The maximum real Waring rank of a ternary quartic

Numbered references in these comments refer to the paper “The maximum real Waring rank of a
ternary quartic”. Theorem 6.6 supplies a line section for Theorem 1.6. Its two cases give the
upper bound in Theorem 1.2 by Proposition 2.5 and Proposition 4.9. Proposition 3.2 proves that
the bound is attained.
-/

noncomputable section
namespace TernaryQuartics
open Spectral

/-- Theorem 6.6. A zero on a frame gives a special line for T or its negative. -/
theorem line_section (T : Polar) : SpecialLine T ∨ SpecialLine T.neg := by
  obtain ⟨p,q,n,hf,hz⟩ := spin_zero (Spin.field T) (Spin.field_cont T) (Spin.field_rotate T)
  exact Spin.section_of_zero T p q n _ _ _ hf (Spin.expansion T p q) (Spin.field_zero hz)

private theorem normalized_alternative {T : Polar} (h : SpecialLine T) :
    MixedZero T ∨ RegularTrisecant T :=
  alternative_of_regular h Polar.exists_regular

private theorem det_neg (T : Polar) (e x : V) :
    (hessian T.neg e x).det = -(hessian T e x).det := by
  have h : hessian T.neg e x = -hessian T e x := by
    ext i j
    rfl
  rw [h,Matrix.det_neg,Fintype.card_fin]
  ring

/-- Theorem 1.6. Negation preserves both the independent mixed zero and the regular trisecant
conditions. -/
theorem geometric_alternative (T : Polar) : MixedZero T ∨ RegularTrisecant T := by
  rcases line_section T with hl | hl
  · exact normalized_alternative hl
  rcases normalized_alternative hl with ⟨p,q,hi,h⟩ | ⟨e,k,ha,hr⟩
  · left
    refine ⟨p,q,hi,?_⟩
    intro u v
    exact neg_eq_zero.mp (h u v)
  · right
    refine ⟨e,k,?_,?_⟩
    · simpa only [det_neg, neg_ne_zero] using ha
    · simpa only [ThreeRoots, det_neg, neg_ne_zero, neg_eq_zero] using hr

/-- Proof of Theorem 1.2. The two branches are Proposition 2.5 and Proposition 4.9. -/
theorem polar_seven (T : Polar) : HasLength T.form 7 := by
  rcases geometric_alternative T with ⟨p,q,hi,h⟩ | hr
  · exact T.mixed_bound p q hi h
  · exact regular_seven hr

/-- The universal clause of Theorem 1.2 for a function represented by a symmetric four-linear
form. -/
theorem upper_bound (F : V → ℝ) (hF : IsQuartic F) : HasLength F 7 := by
  obtain ⟨T,rfl⟩ := hF
  exact polar_seven T

/-- The functional form of Theorem 1.2. The witness comes from Proposition 3.2. -/
theorem maximum_rank_seven : MaximumRankSeven := ⟨upper_bound,sharpness⟩

end TernaryQuartics
