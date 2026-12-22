import TernaryQuartics.Extremum
import TernaryQuartics.Reduction

/-!
# Assembling the geometric alternative

Proposition 5.8 and the proof of Theorem 1.6. The normalized special line in Definition 6.1 is
supplied separately. Here the sign conditions control the kernels on that line.
-/

noncomputable section
namespace TernaryQuartics
open Spectral
open scoped Matrix

/-- Definition 1.5. Existence of a pair with invertible Qₑ and three distinct real projective
roots. -/
def RegularTrisecant (T : Polar) : Prop :=
  ∃ e k, (hessian T e e).det ≠ 0 ∧
    ThreeRoots (fun s t => (hessian T e (s • e + t • k)).det)

/-- Definition 6.1. Either Qₚ vanishes on the plane or the section is the normalized positive
square. -/
def SpecialLine (T : Polar) : Prop :=
  (∃ p q n, Polar.Frame p q n ∧ T.TotallyIsotropic p p q) ∨
  (∃ p q n, (Polar.columns p q n).det ≠ 0 ∧ T.SquareSection p q)

namespace Polar

/-- Failure of case (i) of Theorem 1.6 forces the kernel of Lₚ into the span of p for nonzero
p. -/
theorem proportional {T : Polar} (h : ¬ MixedZero T) {p : V} (hp : p ≠ 0)
    (v : V) (hz : T.B p v = 0) : ∃ c : ℝ, c • p = v := by
  by_contra! hn
  apply h
  refine ⟨v, p, linearIndependent_fin2.mpr ⟨hp, hn⟩, ?_⟩
  intro x y
  rw [T.swap₁]
  exact congrFun (congrFun hz x) y

/-- Proposition 5.8. The sign conditions rule out every independent kernel direction. -/
theorem radial {T : Polar} (hm : ¬ MixedZero T)
    (hs : T.SemidefiniteKernels)
    (hc : ∀ p u n, Frame p u n → u ∈ T.polarKernel p → T.ContactSign p u)
    (p : V) (hp : p ≠ 0) (u : V) (hu : u ∈ T.polarKernel p) :
    ∃ c : ℝ, c • p = u := by
  by_contra! hn
  have hu' : u ≠ 0 := by
    intro h
    exact hn 0 (by simp [h])
  have opp (t : ℝ) : t • u ≠ p := by
    intro h
    have ht : t ≠ 0 := by
      intro ht
      rw [ht, zero_smul] at h
      exact hp h.symm
    exact hn t⁻¹ (by rw [← h, inv_smul_smul₀ ht])
  obtain ⟨n,a,b,c,coords⟩ := independent_frame p u (linearIndependent_fin2.mpr ⟨hu',opp⟩)
  have fr : Frame p u n := ⟨hp, hu', hn, opp,
    fun x => ⟨lin a x, lin b x, lin c x, coords x⟩⟩
  have rev : Frame u p n := by
    refine ⟨hu',hp,opp,hn,?_⟩
    intro x
    refine ⟨lin b x,lin a x,lin c x,?_⟩
    rw [add_comm (lin b x • u), ← coords x]
  exact no_kernel_of_sign fr hs hu (proportional hm hp) (proportional hm hu')
    (hc p u n fr hu) (hc u p n rev)

/-- Proposition 5.8. A radial kernel is zero wherever F does not vanish. -/
theorem regular_of_radial {T : Polar}
    (hr : ∀ p : V, p ≠ 0 → ∀ u ∈ T.polarKernel p, ∃ c : ℝ, c • p = u)
    (p : V) (hf : T.form p ≠ 0) : (hessian T p p).det ≠ 0 := by
  intro hd
  obtain ⟨u, hu, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hk : u ∈ T.polarKernel p := by
    intro w
    rw [hessian_eval, hz]
    simp [lin]
  have hp : p ≠ 0 := by
    intro h
    apply hf
    simpa [h,form] using T.smul₁ 0 p p p p
  obtain ⟨c,rfl⟩ := hr p hp u hk
  have h := hk p
  rw [T.smul₃] at h
  exact hu (by rw [(mul_eq_zero.mp h).resolve_right hf, zero_smul])

end Polar

/-- Proof of Theorem 1.6 from the normalized line, semidefiniteness and the contact sign. -/
theorem alternative_of_signs {T : Polar} (hline : SpecialLine T)
    (hs : ¬ RegularTrisecant T → T.SemidefiniteKernels)
    (hc : ¬ MixedZero T → ¬ RegularTrisecant T →
      ∀ p u n, Polar.Frame p u n → u ∈ T.polarKernel p → T.ContactSign p u) :
    MixedZero T ∨ RegularTrisecant T := by
  by_cases hm : MixedZero T
  · exact .inl hm
  right
  by_contra ht
  have hr := Polar.radial hm (hs ht) (hc hm ht)
  rcases hline with ⟨p,q,n,fr,hi⟩ | ⟨p,q,n,hd,hq⟩
  · exact Polar.exclude_triple_section fr (hs ht) (hr p fr.first) hi
  · exact ht (T.trisecant_of_square_section p q n hd hq (Polar.regular_of_radial hr))

end TernaryQuartics
