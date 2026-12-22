import TernaryQuartics.Polar

/-!
# Fourier coefficients of line sections

Definition 6.2 and Lemma 6.3. The mean, second and fourth harmonics in (6.1) give a function
of weight four. Its zero relation selects the two models in Lemma 6.5.
-/

noncomputable section
namespace TernaryQuartics.Spin

def quartic (γ : ℝ) (β α : ℂ) (u v : ℝ) : ℝ :=
  γ * (u^2+v^2)^2 + (β * ((u:ℂ)-Complex.I*v)^2).re * (u^2+v^2) +
    (α * ((u:ℂ)-Complex.I*v)^4).re

def middle (d γ : ℝ) : ℂ :=
  let s := γ / (3*d)
  4*(d:ℂ)*(((s:ℂ)^3+3*s)+Complex.I*((Real.sqrt (1-s^2):ℂ)^3))

def coeff (d γ : ℝ) : ℂ :=
  if 3*d ≤ γ then ↑(8*(γ-d)) else if γ ≤ -(3*d) then ↑(8*(γ+d)) else middle d γ


open scoped ComplexConjugate Topology

def gamma (T : Polar) (p q : V) : ℝ :=
  3 * (T.form p + 2 * T.val p p q q + T.form q) / 8

def beta (T : Polar) (p q : V) : ℂ :=
  ⟨(T.form p - T.form q)/2, T.val p p p q + T.val p q q q⟩

def alpha (T : Polar) (p q : V) : ℂ :=
  ⟨(T.form p - 6*T.val p p q q + T.form q)/8,
    (T.val p p p q - T.val p q q q)/2⟩

/-- The function Φ in Definition 6.2. Conjugation fixes the sign of the rotation weight. -/
def field (T : Polar) (p q : V) : ℂ :=
  conj ((beta T p q)^2 - coeff ‖alpha T p q‖ (gamma T p q) * alpha T p q)

theorem field_zero {T : Polar} {p q : V} (h : field T p q = 0) :
    (beta T p q)^2 = coeff ‖alpha T p q‖ (gamma T p q) * alpha T p q := by
  unfold field at h
  exact sub_eq_zero.mp (by simpa using congrArg (fun z : ℂ => conj z) h)

set_option maxHeartbeats 1200000 in
theorem quartic_expand (γ : ℝ) (β α : ℂ) (x y : ℝ) :
    quartic γ β α x y = γ * (x^2+y^2)^2 +
      β.re * (x^4-y^4) + β.im * (2*x*y*(x^2+y^2)) +
      α.re * (x^4-6*x^2*y^2+y^4) + α.im * (4*x*y*(x^2-y^2)) := by
  unfold quartic
  simp only [pow_succ,pow_zero,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

/-- The harmonic expansion (6.1). -/
theorem expansion (T : Polar) (p q : V) (u v : ℝ) :
    T.form (u • p + v • q) = quartic (gamma T p q) (beta T p q) (alpha T p q) u v := by
  rw [quartic_expand]
  simp only [gamma,beta,alpha,Polar.form,T.add₁,T.add₂,T.add₃,T.add₄,
    T.smul₁,T.smul₂,T.smul₃,T.smul₄,T.swap₁,T.swap₂,T.swap₃]
  ring

private theorem unique {g h : ℝ} {a b c d : ℂ}
    (he : ∀ x y, quartic g a b x y = quartic h c d x y) :
    g = h ∧ a = c ∧ b = d := by
  have h₁ := he 1 0
  have h₂ := he 0 1
  have h₃ := he 1 1
  have h₄ := he (-1) 1
  have h₅ := he 1 2
  simp only [quartic_expand] at h₁ h₂ h₃ h₄ h₅
  refine ⟨?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  all_goals linarith only [h₁,h₂,h₃,h₄,h₅]

private theorem rotate_quartic (γ : ℝ) (β α z : ℂ) (h : ‖z‖ = 1) (u v : ℝ) :
    quartic γ β α (z.re*u-z.im*v) (z.im*u+z.re*v) =
      quartic γ ((conj z)^2 * β) ((conj z)^4 * α) u v := by
  have hz : z.re^2 + z.im^2 = 1 := by
    linarith only [Complex.sq_norm_sub_sq_re z, show ‖z‖^2 = 1 by rw [h,one_pow]]
  have he : (z.re*u-z.im*v)^2 + (z.im*u+z.re*v)^2 = u^2+v^2 := by
    linear_combination (u^2+v^2)*hz
  have hc : ((↑(z.re*u-z.im*v) : ℂ) - Complex.I*↑(z.im*u+z.re*v)) =
      conj z * (↑u - Complex.I*↑v) := by
    apply Complex.ext
    all_goals
      simp [Complex.mul_re,Complex.mul_im]
  unfold quartic
  rw [he,hc,mul_pow,mul_pow,show β * ((conj z)^2 * (↑u-Complex.I*↑v)^2) =
      (conj z)^2 * β * (↑u-Complex.I*↑v)^2 by ring,
    show α * ((conj z)^4 * (↑u-Complex.I*↑v)^4) =
      (conj z)^4 * α * (↑u-Complex.I*↑v)^4 by ring]

/-- The weight-four rotation law of Lemma 6.3. -/
theorem field_rotate (T : Polar) (p q : V) (z : ℂ) (h : ‖z‖ = 1) :
    field T (z.re • p + z.im • q) ((-z.im) • p + z.re • q) = z^4 * field T p q := by
  let r := z.re • p + z.im • q
  let s := (-z.im) • p + z.re • q
  have he (u v : ℝ) : u • r + v • s =
      (z.re*u-z.im*v) • p + (z.im*u+z.re*v) • q := by
    funext i
    simp only [r,s,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have ha (u v : ℝ) :
      quartic (gamma T r s) (beta T r s) (alpha T r s) u v =
        quartic (gamma T p q) ((conj z)^2 * beta T p q) ((conj z)^4 * alpha T p q) u v := by
    rw [← expansion,he,expansion,rotate_quartic _ _ _ z h]
  obtain ⟨hg,hb,ha'⟩ := unique ha
  change field T r s = _
  unfold field
  rw [hg,hb,ha',norm_mul,norm_pow,Complex.norm_conj,h,one_pow,one_mul]
  simp only [map_sub,map_mul,map_pow,starRingEnd_self_apply]
  ring

end TernaryQuartics.Spin
