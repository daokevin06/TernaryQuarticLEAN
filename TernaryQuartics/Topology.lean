import TernaryQuartics.Incidence
import TernaryQuartics.Logarithm
import TernaryQuartics.NoWinding

/-!
# The zero of a field of weight four

Lemma 6.4. The three explicit columns form a basis for every complex parameter. On the unit
circle the first two rotate through twice the argument, giving the eighth power in the
boundary equation.
-/

noncomputable section
namespace TernaryQuartics

private def height (z : ℂ) : ℝ := 1 - z.re^2 - z.im^2
private def first (z : ℂ) : V :=
  ![z.re^2 + height z ^ 2 - z.im^2, 2*z.re*z.im, 2*height z*z.im]
private def second (z : ℂ) : V :=
  ![-2*z.re*z.im, z.re^2 - height z ^ 2 - z.im^2, 2*z.re*height z]
private def third (z : ℂ) : V :=
  ![2*height z*z.im, -2*z.re*height z, z.re^2 - height z ^ 2 + z.im^2]

private theorem frame_det (z : ℂ) :
    (Polar.columns (first z) (second z) (third z)).det ≠ 0 := by
  have he : (Polar.columns (first z) (second z) (third z)).det =
      (z.re^2 + z.im^2 + height z ^ 2)^3 := by
    simp [Polar.columns,first,second,third,Matrix.det_fin_three]
    ring
  rw [he]
  apply pow_ne_zero
  intro h
  have h₁ : z.re^2 = 0 := by nlinarith only [h,sq_nonneg z.re,sq_nonneg z.im,sq_nonneg (height z)]
  have h₂ : z.im^2 = 0 := by nlinarith only [h,sq_nonneg z.re,sq_nonneg z.im,sq_nonneg (height z)]
  norm_num [height,h₁,h₂] at h

private def i₀ : V := ![1,0,0]
private def i₁ : V := ![0,1,0]
private theorem rim (z : ℂ) (hz : ‖z‖ = 1) :
    first z = (z^2).re • i₀ + (z^2).im • i₁ ∧
    second z = (-(z^2).im) • i₀ + (z^2).re • i₁ := by
  have h : height z = 0 := by
    have h' := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h'
    unfold height
    nlinarith
  constructor
  all_goals
    funext j
    fin_cases j
    all_goals simp [first,second,h,i₀,i₁,pow_two]
    all_goals ring

/-- Lemma 6.4. The boundary winding forces a zero on a frame. -/
theorem spin_zero (Φ : V → V → ℂ) (hc : Continuous (fun p : V × V => Φ p.1 p.2))
    (rot : ∀ p q : V, ∀ z : ℂ, ‖z‖ = 1 →
      Φ (z.re • p + z.im • q) ((-z.im) • p + z.re • q) = z^4 * Φ p q) :
    ∃ p q n : V, (Polar.columns p q n).det ≠ 0 ∧ Φ p q = 0 := by
  by_contra! bad
  let f := fun z => Φ (first z) (second z)
  have cf : Continuous f := by
    have cp : Continuous first ∧ Continuous second := by
      constructor
      all_goals
        apply continuous_pi
        intro j
        fin_cases j
        all_goals simp [first,second,height]
        all_goals fun_prop
    exact hc.comp (cp.1.prodMk cp.2)
  have hn : ∀ z, f z ≠ 0 := fun z => bad _ _ _ (frame_det z)
  have edge (z : ℂ) (hz : ‖z‖ = 1) : f z = z^8 * Φ i₀ i₁ := by
    obtain ⟨ha,hb⟩ := rim z hz
    rw [show f z = Φ _ _ from rfl,ha,hb,rot _ _ _ (by simp [norm_pow,hz]),← pow_mul]
  obtain ⟨g,hg,he⟩ := boundary_log f cf hn
  have h0 : Φ i₀ i₁ ≠ 0 := by simpa [edge 1 norm_one] using hn 1
  exact no_winding _ h0 g hg (fun z hz => (he z).trans (edge z hz))

end TernaryQuartics
