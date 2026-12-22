import TernaryQuartics.Binary

/-!
# The binary remainder when a trisecant moves

Lemma 2.4. Multiplying the moment determinant by t removes the pole. Its sign at zero
determines which side gives (2.1) for the final binary term of (4.2).
-/

noncomputable section

open Filter
open scoped Topology

namespace TernaryQuartics

/-- A continuous function nonzero at zero has the same sign as the
parameter at some nonzero point of any neighborhood of zero. -/
private theorem choose_side (D : ℝ → ℝ) (P : ℝ → Prop)
    (hc : ContinuousAt D 0) (hne : D 0 ≠ 0) (hP : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t : ℝ, t ≠ 0 ∧ P t ∧ 0 < t * D t := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), D t < 0 :=
      Filter.Tendsto.eventually_lt_const hn hc
    have hleft : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hpt, hdt⟩ :=
      (hleft.and ((hP.and hneg).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, ht.ne, hpt, mul_pos_of_neg_of_neg ht hdt⟩
  · have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D t :=
      Filter.Tendsto.eventually_const_lt hp hc
    have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hpt, hdt⟩ :=
      (hright.and ((hP.and hpos).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, ht.ne', hpt, mul_pos ht hdt⟩

/-- Lemma 2.4. At least one of the first three limiting coefficients is nonzero. P retains any
required neighborhood conditions. -/
theorem binary_moving (m : ℝ → Fin 5 → ℝ) (b : ℝ → ℝ) (P : ℝ → Prop)
    (hm : ContinuousAt m 0) (hb : ContinuousAt b 0) (hb0 : b 0 ≠ 0)
    (h0 : ¬ (m 0 0 = 0 ∧ m 0 1 = 0 ∧ m 0 2 = 0))
    (hP : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t : ℝ, t ≠ 0 ∧ P t ∧ BinLength (fun x y => bin (m t) x y - (b t / t)*y^4) 3 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, secondMoment (m 0) r ≠ 0 := by
    by_contra! h
    have hz := h 0
    have hp := h 1
    have hn := h (-1)
    unfold secondMoment at hz hp hn
    apply h0
    exact ⟨by linarith only [hz,hp,hn], by linarith only [hz,hp,hn],
      by linarith only [hz,hp,hn]⟩
  let D : ℝ → ℝ := fun t =>
    secondMoment (m t) r * (t * bin (m t) r 1 - b t) - t * (thirdMoment (m t) r)^2
  have hc : ContinuousAt D 0 := by
    have hs : Continuous (fun k : Fin 5 → ℝ => secondMoment k r) := by
      unfold secondMoment
      fun_prop
    have ht : Continuous (fun k : Fin 5 → ℝ => thirdMoment k r) := by
      unfold thirdMoment
      fun_prop
    have hf : Continuous (fun k : Fin 5 → ℝ => bin k r 1) := by
      unfold bin
      fun_prop
    exact ((hs.continuousAt.comp hm).mul
      ((continuousAt_id.mul (hf.continuousAt.comp hm)).sub hb)).sub
        (continuousAt_id.mul ((ht.continuousAt.comp hm).pow 2))
  have hne : D 0 ≠ 0 := by
    simp [D, hr, hb0]
  obtain ⟨t, ht, hpt, hpos⟩ := choose_side D P hc hne hP
  have heq : t * D t = t^2 *
      (secondMoment (m t) r * (bin (m t) r 1 + -(b t / t)) - (thirdMoment (m t) r)^2) := by
    have hdiv : (b t / t) * t = b t := div_mul_cancel₀ _ ht
    dsimp [D]
    linear_combination (t * secondMoment (m t) r) * hdiv
  rw [heq] at hpos
  have hdet := sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg t))
  refine ⟨t, ht, hpt, ?_⟩
  simpa only [sub_eq_add_neg, neg_mul] using shifted_three (m t) r (-(b t / t)) hdet

end TernaryQuartics
