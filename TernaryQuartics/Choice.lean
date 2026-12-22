import TernaryQuartics.Stability
import TernaryQuartics.Tangent
import TernaryQuartics.Squares

/-!
# Completing the choice of a cyclic line

Lemma 4.6 and Proposition 4.9. Choose a regular pair off the quartic under failure of the
bound. The linewise identity of Lemma 4.8 recovers a single symmetric bilinear form.
-/

noncomputable section
open Filter
open scoped Topology
namespace TernaryQuartics.Spectral

/-- First assertion of Lemma 4.6. Some regular pair with the same k lies off the quartic. -/
theorem Good.off_quartic {T : Polar} {e k : V} (h : Good T e k)
    (bad : ¬ HasLength T.form 7) :
    ∃ a, Good T a k ∧ T.form a ≠ 0 := by
  by_contra! hn
  have hz : T.form = fun _ => 0 := by
    funext u
    have hv : (fun t : ℝ => T.form (e + t • (u-e))) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [h.nearby (u-e)] with t ht
      exact hn _ ht
    have ha : AnalyticOnNhd ℝ (fun t : ℝ => T.form (e + t • (u-e))) Set.univ := by
      intro t _
      simp only [T.line]
      fun_prop
    have he := ha.eq_of_eventuallyEq analyticOnNhd_const hv
    simpa using congrFun he 1
  apply bad
  rw [hz]
  exact zero_length 7

private def recovered (T : Polar) (e : V) : LinearMap.BilinForm ℝ V := by
  refine LinearMap.mk₂ ℝ (fun x y => 3 * T.val e e x y -
    2 * T.form e * (T.cubic x e / T.form e) * (T.cubic y e / T.form e)) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [Polar.cubic,T.add₁,T.add₃,T.add₄,T.smul₁,T.smul₃,T.smul₄,smul_eq_mul]
    ring

private theorem recovered_symm (T : Polar) (e : V) : (recovered T e).IsSymm := by
  constructor
  intro x y
  simp only [recovered,LinearMap.mk₂_apply]
  rw [T.swap₃]
  ring

/-- Proof of Proposition 4.9. Write u = r e + w with w tangent at e and apply Lemma 4.8. -/
private theorem recovered_eq {T : Polar} {e k : V} (h : Good T e k) (hf : T.form e ≠ 0)
    (bad : ¬ HasLength T.form 7) (u : V) :
    T.form u = (1 / T.form e) * (recovered T e u u)^2 := by
  let r := T.cubic u e / T.form e
  let w := u + (-r) • e
  have hr : r * T.form e = T.cubic u e := div_mul_cancel₀ _ hf
  have hw : T.cubic w e = 0 := by
    change T.val (u + (-r) • e) e e e = 0
    rw [T.add₁,T.smul₁,neg_mul]
    exact sub_eq_zero.mpr hr.symm
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), T.TangentVanishes (e + t • w) := by
    have hc : ContinuousAt (fun t : ℝ => T.form (e + t • w)) 0 := by
      simp only [T.line]
      fun_prop
    have hn : T.form (e + (0:ℝ) • w) ≠ 0 := by simpa using hf
    filter_upwards [h.nearby w, hc.eventually_ne hn] with t hg ht
    exact noncyclic_tangent T _ hg.1 ht (hg.noncyclic bad)
  have hq : T.form e * r^2 + 3 * T.val e e w w = recovered T e u u := by
    have hu : T.val e e u e = T.cubic u e := by
      rw [T.swap₂,T.swap₁,Polar.cubic]
    have hu' : T.val e e e u = T.cubic u e := by rw [T.swap₃,hu]
    simp only [w,T.add₃,T.add₄,T.smul₃,T.smul₄,hu,hu',recovered,LinearMap.mk₂_apply]
    change T.form e * r^2 + 3 * (T.val e e u u + -r * T.cubic u e +
      (-r * T.cubic u e + -r * (-r * T.form e))) = 3 * T.val e e u u - 2 * T.form e * r * r
    linear_combination 6*r*hr
  have hsum : r • e + w = u := by
    unfold w
    rw [neg_smul,add_left_comm,add_neg_cancel,add_zero]
  have ht' := T.tangent_square e w hf hw ht r
  rw [hsum,hq] at ht'
  rw [ht']
  ring

/-- Proposition 4.9. A regular trisecant suffices without an initial cyclicity assumption. -/
theorem regular_seven {T : Polar} (h : RegularTrisecant T) : HasLength T.form 7 := by
  obtain ⟨e,k,ha,hr⟩ := h
  have hg : Good T e k := ⟨ha,hr⟩
  by_contra bad
  obtain ⟨a,ha',hf⟩ := hg.off_quartic bad
  have eq := funext (recovered_eq ha' hf bad)
  apply bad
  rw [eq]
  exact square_bilinear (recovered T a) (recovered_symm T a) (1 / T.form a)

end TernaryQuartics.Spectral
