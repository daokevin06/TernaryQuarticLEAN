import TernaryQuartics.Spin
import TernaryQuartics.Sign
import TernaryQuartics.Alternative

/-!
# The two models at a zero of the harmonic expression

Lemma 6.5. Match the harmonic coefficients by rotating the frame. The outer cases give a
quadratic square up to sign, and the middle case gives a triple root. Fourth powers and the
zero section are included.
-/

noncomputable section
namespace TernaryQuartics.Spin
open Polar
open scoped Matrix

set_option maxHeartbeats 1300000 in
private theorem changed {p q n : V} (hf : (columns p q n).det ≠ 0)
    (a b c d : ℝ) (hn : a*d - b*c ≠ 0) :
    (columns (a • p + b • q) (c • p + d • q) n).det ≠ 0 := by
  have eq : (columns (a • p + b • q) (c • p + d • q) n).det =
      (a*d - b*c) * (columns p q n).det := by
    simp [columns, Matrix.det_fin_three]
    ring
  rw [eq]
  exact mul_ne_zero hn hf

set_option maxHeartbeats 1300000 in
private theorem frame_of_det {p q n : V} (hf : (columns p q n).det ≠ 0) :
    Frame p q n := by
  refine ⟨?_, ?_, ?_, ?_, span_of_frame hf⟩
  · intro h
    exact hf (by simp [h, columns, Matrix.det_fin_three])
  · intro h
    exact hf (by simp [h, columns, Matrix.det_fin_three])
  · intro a h
    apply hf
    simp [← h, columns, Matrix.det_fin_three]
    ring
  · intro a h
    apply hf
    simp [← h, columns, Matrix.det_fin_three]
    ring

/-- The factor x³ gives a triple point at the second basis vector. -/
private theorem triple (T : Polar) (p q n : V) (hf : (columns p q n).det ≠ 0)
    (a b : ℝ) (h : ∀ x y : ℝ, T.form (x • p + y • q) = x^3 * (a*x + b*y)) :
    SpecialLine T := by
  have hs : (columns q p n).det ≠ 0 := by
    simpa using changed hf 0 1 1 0 (by norm_num)
  refine Or.inl ⟨q,p,n,frame_of_det hs,?_⟩
  have hp : T.form p = a := by simpa using h 1 0
  have hq : T.form q = 0 := by simpa using h 0 1
  have line (t : ℝ) : 4*t*T.cubic p q + 6*t^2*T.val q q p p +
      4*t^3*T.cubic q p = t^3*b := by
    have he := h t 1
    rw [one_smul, add_comm, T.line, hp, hq, T.swap₂ p p q q,
      T.swap₁ p q p q, T.swap₃ q p p q, T.swap₂ q p q p] at he
    linear_combination he
  have h1 : T.cubic p q = 0 := by linarith only [line 1,line (-1),line 2]
  have h2 : T.val q q p p = 0 := by linarith only [line 1,line (-1)]
  refine ⟨hq,?_,h2⟩
  rw [T.swap₃,T.swap₂,T.swap₁]
  exact h1

set_option maxHeartbeats 1500000 in
/-- Recover the polarized square section from the restriction of the quartic. -/
private theorem polar_square (T : Polar) (p q : V)
    (h : ∀ x y : ℝ, T.form (x • p + y • q) = (x^2 + y^2)^2) : T.SquareSection p q := by
  have hp : T.form p = 1 := by simpa using h 1 0
  have hq : T.form q = 1 := by simpa using h 0 1
  have line (t : ℝ) : 4*t*T.cubic q p + 6*t^2*T.val p p q q +
      4*t^3*T.cubic p q = 2*t^2 := by
    have he := h 1 t
    rw [one_smul, T.line, hp, hq, T.swap₂ q q p p,
      T.swap₁ q p q p, T.swap₃ p q q p, T.swap₂ p q p q] at he
    linear_combination he
  have h1 : T.cubic q p = 0 := by linarith only [line 1,line (-1),line 2]
  have h2 : T.val p p q q = 1/3 := by linarith only [line 1,line (-1)]
  have h3 : T.cubic p q = 0 := by linarith only [line 1,line (-1),line 2]
  intro u v w z
  simp only [planePoint, pair, form, cubic, T.add₁, T.add₂, T.add₃, T.add₄,
    T.smul₁, T.smul₂, T.smul₃, T.smul₄, T.swap₁, T.swap₂, T.swap₃] at hp hq h1 h2 h3 ⊢
  simp only [hp,hq,h1,h2,h3]
  ring

set_option maxHeartbeats 1300000 in
private theorem model_square (T : Polar) (p q n : V) (hf : (columns p q n).det ≠ 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y : ℝ, T.form (x • p + y • q) = (a*x^2 + b*y^2)^2) :
    SpecialLine T := by
  by_cases hz : b = 0
  · apply triple T p q n hf (a^2) 0
    intro x y
    rw [h, hz]
    ring
  have hb' := lt_of_le_of_ne hb (Ne.symm hz)
  by_cases hz' : a = 0
  · have hs : (columns q p n).det ≠ 0 := by
      simpa using changed hf 0 1 1 0 (by norm_num)
    apply triple T q p n hs (b^2) 0
    intro x y
    rw [add_comm, h, hz']
    ring
  have ha' := lt_of_le_of_ne ha (Ne.symm hz')
  let r := (Real.sqrt a)⁻¹
  let s := (Real.sqrt b)⁻¹
  have hr : a * r^2 = 1 := by
    rw [show r = (Real.sqrt a)⁻¹ from rfl, inv_pow, Real.sq_sqrt ha, mul_inv_cancel₀ hz']
  have hs : b * s^2 = 1 := by
    rw [show s = (Real.sqrt b)⁻¹ from rfl, inv_pow, Real.sq_sqrt hb, mul_inv_cancel₀ hz]
  have det : (columns (r • p) (s • q) n).det ≠ 0 := by
    have nd : r*s - 0*0 ≠ 0 := by
      rw [zero_mul, sub_zero]
      unfold r s
      positivity
    simpa using changed hf r 0 0 s nd
  refine Or.inr ⟨r • p,s • q,n,det,polar_square T _ _ ?_⟩
  intro x y
  rw [smul_smul, smul_smul, h, mul_pow, mul_pow, mul_left_comm a, mul_left_comm b, hr, hs,
    mul_one, mul_one]

/-- Matching the fourth coefficient and the square of the second leaves
a choice of rotation by a quarter turn. A complex square root makes that
choice while matching the second coefficient exactly. -/
private theorem match_model (α β α₀ β₀ c : ℂ) (ha : ‖α₀‖ = ‖α‖)
    (h : β^2 = c * α) (h₀ : β₀^2 = c * α₀) (hz : β₀ = 0 → α₀ = 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ β = w^2 * β₀ ∧ α = w^4 * α₀ := by
  by_cases hb : β₀ = 0
  · have zero : α = 0 := norm_eq_zero.mp (by rw [← ha, hz hb, norm_zero])
    have hβ : β = 0 := by
      rw [zero, mul_zero] at h
      exact pow_eq_zero h
    exact ⟨1,norm_one,by simp [hβ,hb],by simp [zero,hz hb]⟩
  have hn : c * α₀ ≠ 0 := by
    rw [← h₀]
    exact pow_ne_zero 2 hb
  have hc : c ≠ 0 := left_ne_zero_of_mul hn
  have hα : α₀ ≠ 0 := right_ne_zero_of_mul hn
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (β/β₀) (by decide : 0 < 2)
  have he : β = w^2 * β₀ := by rw [hw, div_mul_cancel₀ _ hb]
  have hf : α = w^4 * α₀ := by
    apply mul_left_cancel₀ hc
    rw [← h, he, mul_pow, h₀]
    ring
  have hu : ‖w‖ ^ 4 = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hα)
    rw [one_mul, ← norm_pow, ← norm_mul, ← hf, ha]
  have h1 : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp
    apply (sq_eq_sq₀ (sq_nonneg ‖w‖) (sq_nonneg (1 : ℝ))).mp
    rw [← pow_mul, show 2 * 2 = (4 : ℕ) by decide, hu, one_pow, one_pow]
  exact ⟨w,h1,he,hf⟩

set_option maxHeartbeats 1300000 in
private theorem rotated_model (T : Polar) (p q n : V) (γ : ℝ) (β α β₀ α₀ c : ℂ)
    (frame : (columns p q n).det ≠ 0)
    (eq : ∀ u v : ℝ, T.form (u • p + v • q) = quartic γ β α u v)
    (ha : ‖α₀‖ = ‖α‖) (h : β^2 = c * α) (h₀ : β₀^2 = c * α₀)
    (hz : β₀ = 0 → α₀ = 0) :
    ∃ P Q : V, (columns P Q n).det ≠ 0 ∧
      ∀ u v : ℝ, T.form (u • P + v • Q) = quartic γ β₀ α₀ u v := by
  obtain ⟨w,hw,hb,hα⟩ := match_model α β α₀ β₀ c ha h h₀ hz
  have hn : w.re^2 + w.im^2 = 1 := by
    have hh : ‖w‖^2 = 1 := by rw [hw,one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hh
    exact hh
  let P := w.re • p + w.im • q
  let Q := (-w.im) • p + w.re • q
  refine ⟨P,Q,changed frame w.re w.im (-w.im) w.re (by linarith only [hn]),?_⟩
  intro u v
  let x := w.re*u - w.im*v
  let y := w.im*u + w.re*v
  have hxy : x^2 + y^2 = u^2 + v^2 := by
    dsimp [x,y]
    linear_combination (u^2 + v^2) * hn
  have he : w * ((x : ℂ) - Complex.I * y) = (u : ℂ) - Complex.I * v := by
    apply Complex.ext
    · simp [x,y]
      linear_combination u * hn
    · simp [x,y]
      linear_combination -v * hn
  have hp : u • P + v • Q = x • p + y • q := by
    unfold P Q x y
    module
  have power (m : ℕ) (z : ℂ) :
      w^m * z * ((x:ℂ)-Complex.I*y)^m = z * ((u:ℂ)-Complex.I*v)^m := by
    rw [mul_comm (w^m), mul_assoc, ← mul_pow, he]
  rw [hp, eq, hb, hα]
  unfold quartic
  rw [power, power, hxy]

set_option maxHeartbeats 1300000 in
private theorem model_outer (γ R r d u v : ℝ)
    (hR : R^2 = γ - d) (hr : r^2 = 2*d) :
    quartic γ (↑(2*R*r)) (↑d) u v = ((R+r)*u^2 + (R-r)*v^2)^2 := by
  have hg : γ = R^2 + r^2/2 := by linarith
  have hd : d = r^2/2 := by linarith
  rw [hg,hd]
  simp [quartic, pow_succ]
  ring

set_option maxHeartbeats 1300000 in
private theorem outer (T : Polar) (p q n : V) (γ : ℝ) (β α : ℂ)
    (frame : (columns p q n).det ≠ 0)
    (eq : ∀ u v : ℝ, T.form (u • p + v • q) = quartic γ β α u v)
    (bound : 3 * ‖α‖ ≤ γ) (zero : β^2 = ↑(8 * (γ-‖α‖)) * α) :
    SpecialLine T := by
  let d := ‖α‖
  have hd : 0 ≤ d := norm_nonneg α
  change 3 * d ≤ γ at bound
  let R := Real.sqrt (γ-d)
  let r := Real.sqrt (2*d)
  have hR : R^2 = γ-d := Real.sq_sqrt (by linarith only [hd, bound])
  have hr : r^2 = 2*d := Real.sq_sqrt (by positivity)
  have hle : r ≤ R := Real.sqrt_le_sqrt (by linarith only [bound])
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have norm : ‖(d:ℂ)‖ = ‖α‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hd]
  have sqr : (↑(2*R*r):ℂ)^2 = ↑(8*(γ-d)) * (d:ℂ) := by
    norm_cast
    rw [mul_pow,mul_pow,hR,hr]
    ring
  have nz : (↑(2*R*r):ℂ) = 0 → (d:ℂ) = 0 := by
    intro h
    norm_cast at h ⊢
    by_contra hne
    have hr' : 0 < r := Real.sqrt_pos.mpr (mul_pos two_pos (lt_of_le_of_ne hd (Ne.symm hne)))
    exact (mul_pos (mul_pos two_pos (hr'.trans_le hle)) hr').ne' h
  obtain ⟨P,Q,hf,he⟩ := rotated_model T p q n γ β α ↑(2*R*r) ↑d _
    frame eq norm zero sqr nz
  apply model_square T P Q n hf (R+r) (R-r) (by linarith) (sub_nonneg.mpr hle)
  intro x y
  exact (he x y).trans (model_outer γ R r d x y hR hr)

private def alphaModel (d s t : ℝ) : ℂ := d * ((s:ℂ) + Complex.I*t)
private def betaModel (d s t : ℝ) : ℂ := 2*d * (2*(s:ℂ) + Complex.I*t)

set_option maxHeartbeats 1500000 in
private theorem model_inner (d s t u v : ℝ) :
    quartic (3*d*s) (betaModel d s t) (alphaModel d s t) u v =
      u^3 * (8*d*s*u + 8*d*t*v) := by
  simp [quartic, betaModel, alphaModel, pow_succ]
  ring

set_option maxHeartbeats 1300000 in
private theorem inner (T : Polar) (p q n : V) (γ : ℝ) (β α : ℂ)
    (frame : (columns p q n).det ≠ 0)
    (eq : ∀ u v : ℝ, T.form (u • p + v • q) = quartic γ β α u v)
    (lo : -(3*‖α‖) < γ) (hi : γ < 3*‖α‖) (zero : β^2 = middle ‖α‖ γ * α) :
    SpecialLine T := by
  let d := ‖α‖
  have hd : 0 < d := by
    unfold d
    linarith only [lo,hi]
  have h3 : 0 < 3*d := by positivity
  let s := γ/(3*d)
  let t := Real.sqrt (1-s^2)
  have hs : γ = 3*d*s := (mul_div_cancel₀ _ h3.ne').symm
  have hs1 : -1 < s := (lt_div_iff₀ h3).mpr (by simpa using lo)
  have hs2 : s < 1 := (div_lt_iff₀ h3).mpr (by simpa using hi)
  have ht : t^2 = 1-s^2 := Real.sq_sqrt (by nlinarith)
  have hn : ‖alphaModel d s t‖ = ‖α‖ := by
    have unit : ‖(s:ℂ) + Complex.I*t‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      nlinarith only [ht]
    rw [alphaModel,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg hd.le]
  have hmodel : betaModel d s t ^ 2 = middle d γ * alphaModel d s t := by
    change betaModel d s t ^ 2 =
      4*(d:ℂ)*(((s:ℂ)^3+3*s)+Complex.I*((t:ℂ)^3)) * alphaModel d s t
    apply Complex.ext
    · simp [alphaModel, betaModel, pow_succ]
      linear_combination 4*d^2*(t^2 - s^2) * ht
    · simp [alphaModel, betaModel, pow_succ]
      linear_combination -4*d^2*s*t * ht
  have hz : betaModel d s t = 0 → alphaModel d s t = 0 := by
    intro h
    have hi' := congrArg Complex.im h
    simp [betaModel] at hi'
    have ht' : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
    exfalso
    simp [hd.ne',ht'.ne'] at hi'
  obtain ⟨P,Q,hf,he⟩ := rotated_model T p q n γ β α (betaModel d s t) (alphaModel d s t) _
    frame eq hn zero hmodel hz
  apply triple T P Q n hf (8*d*s) (8*d*t)
  intro x y
  rw [he, hs]
  exact model_inner d s t x y

/-- Lemma 6.5. Match the two outer cases and the middle case, allowing negation of T. -/
theorem section_of_zero (T : Polar) (p q n : V) (γ : ℝ) (β α : ℂ)
    (frame : (columns p q n).det ≠ 0)
    (eq : ∀ u v : ℝ, T.form (u • p + v • q) = quartic γ β α u v)
    (zero : β^2 = coeff ‖α‖ γ * α) :
    SpecialLine T ∨ SpecialLine T.neg := by
  unfold coeff at zero
  split_ifs at zero with high low
  · exact Or.inl (outer T p q n γ β α frame eq high zero)
  · refine Or.inr (outer T.neg p q n (-γ) (-β) (-α) frame ?_ ?_ ?_)
    · intro u v
      change -T.form (u • p + v • q) = _
      rw [eq]
      simp [quartic]
      ring
    · rw [norm_neg]
      linarith only [low]
    · rw [neg_sq,zero,norm_neg]
      push_cast
      ring
  · exact Or.inl (inner T p q n γ β α frame eq (lt_of_not_ge low) (lt_of_not_ge high) zero)

end TernaryQuartics.Spin
