import TernaryQuartics.Polar

/-!
# The square obstruction to cyclicity

Lemma 4.7 describes the vanishing condition. In Lemma 4.8 the nearby condition yields a
polynomial identity. Cancel t and take the right limit at zero.
-/

noncomputable section
open Filter
open scoped Topology
namespace TernaryQuartics.Polar

theorem tangent_coefficients (a b c d δ : ℝ) (hd : δ ≠ 0)
    (h : ∀ r s : ℝ, -δ*s*(3*a*r^2 + 2*b*r*s + c*s^2) +
       r*(b*r^2 + 2*c*r*s + 3*d*s^2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb : b = 0 := by simpa using h 1 0
  have hc : c = 0 := by simpa [hd] using h 0 1
  subst b
  subst c
  have ha : δ * a = 0 := by linarith only [h 1 1, h 1 (-1)]
  have hh : d = 0 := by linarith only [h 1 1, h 1 (-1)]
  exact ⟨(mul_eq_zero.mp ha).resolve_left hd, rfl, rfl, hh⟩

/-- Lemma 4.7. The cubic polar at a vanishes on ker dFₐ. -/
def TangentVanishes (T : Polar) (a : V) : Prop :=
  ∀ b, T.cubic b a = 0 → T.cubic a b = 0

private theorem odd_terms (T : Polar) (e w : V)
    (hw : T.cubic w e = 0) (he : T.cubic e w = 0)
    (r s t u : ℝ) :
    T.cubic (r • e + s • w) (t • e + u • w) =
    r * t^3 * T.form e + 3*(r*t*u^2 + s*t^2*u)*T.val e e w w +
      s*u^3*T.form w := by
  simp only [cubic, form, T.add₁, T.add₂, T.add₃, T.add₄,
    T.smul₁, T.smul₂, T.smul₃, T.smul₄, T.swap₁, T.swap₂, T.swap₃] at hw he ⊢
  rw [hw, he]
  ring

set_option maxHeartbeats 1200000 in
/-- Lemma 4.8. The tangent condition along a line forces the square identity. -/
theorem tangent_square (T : Polar) (e w : V) (he : T.form e ≠ 0)
    (hw : T.cubic w e = 0)
    (hloc : ∀ᶠ t in 𝓝 (0 : ℝ), T.TangentVanishes (e + t • w))
    (x : ℝ) :
    T.form (x • e + w) = (T.form e * x^2 + 3 * T.val e e w w)^2 / T.form e := by
  have h0 := hloc.self_of_nhds
  simp only [zero_smul, add_zero] at h0
  have hwe := h0 w hw
  let q := T.val e e w w
  let A := fun t : ℝ => T.form e + 3*t^2*q
  let C := fun t : ℝ => 3*q + t^2*T.form w
  let b := fun t : ℝ => (-(t*C t)) • e + A t • w
  have aux (t : ℝ) : T.cubic (b t) (e + t • w) = 0 := by
    have h := T.odd_terms e w hw hwe (-(t*C t)) (A t) 1 t
    rw [one_smul] at h
    unfold b
    rw [h]
    dsimp [A, C, q]
    ring
  let D := fun t : ℝ => (A t)^3 * T.form w - 3*(A t)^2*C t*q +
    3*A t*t^2*(C t)^2*q - t^2*(C t)^3*T.form e
  have vanish : ∀ᶠ t in 𝓝[>] (0 : ℝ), D t = 0 := by
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hloc.filter_mono nhdsWithin_le_nhds, pos] with t ht hpos
    apply mul_left_cancel₀ hpos.ne'
    rw [mul_zero, ← ht (b t) (aux t)]
    have hz := T.odd_terms e w hw hwe 1 t (-(t*C t)) (A t)
    rw [one_smul] at hz
    unfold b
    rw [hz]
    dsimp [D,q]
    ring
  have cont : Continuous D := by
    unfold D A C
    fun_prop
  have hright : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (D 0)) := cont.continuousAt.continuousWithinAt
  have eq : D =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := vanish
  have hd : D 0 = 0 := tendsto_nhds_unique hright (tendsto_const_nhds.congr' eq.symm)
  have final : T.form e * T.form w = 9 * q^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    dsimp [D,A,C] at hd
    linear_combination hd
  rw [add_comm, T.line, hw, hwe]
  apply (eq_div_iff he).mpr
  unfold q at final
  linear_combination final

end TernaryQuartics.Polar
