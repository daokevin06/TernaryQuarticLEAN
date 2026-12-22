import TernaryQuartics.Basic

/-!
# Equilateral triangles and squares of quadratics

Lemma 2.6 and (2.3). Use the same three directions at two heights, then correct the pure
fourth power. The linear forms may be dependent.
-/

noncomputable section

namespace TernaryQuartics

/-- The polynomial H(h) in Lemma 2.6 with the second input already scaled by √3. -/
private def average (x y z h : ℝ) : ℝ :=
  ((2*x + h*z)^4 + (-x + y + h*z)^4 + (-x - y + h*z)^4) / 18

private theorem average_eq (x y z h : ℝ) :
    average x y z h =
      (x^2 + y^2 / 3)^2 + h * (4/3 * (x^3 - x*y^2)) * z +
      2*h^2*(x^2 + y^2 / 3)*z^2 + h^4*z^4/6 := by
  unfold average
  ring

/-- The linear term of each triangle disappears in this difference. -/
private theorem two_heights (x y z s t : ℝ) (hst : s ≠ t) :
    (x^2 + y^2/3 - s*t*z^2)^2 =
      (s * average x y z t - t * average x y z s) / (s-t) +
      ((s*t)^2 + s*t*(s^2 + s*t + t^2)/6) * z^4 := by
  rw [average_eq, average_eq]
  have h : s - t ≠ 0 := sub_ne_zero.mpr hst
  field_simp
  ring

private def lift₁ (a c : V) (h : ℝ) : V := (2 : ℝ) • a + h • c
private def lift₂ (a b c : V) (h : ℝ) : V :=
  ((-1 : ℝ) • a + Real.sqrt 3 • b) + h • c
private def lift₃ (a b c : V) (h : ℝ) : V :=
  ((-1 : ℝ) • a + (-Real.sqrt 3) • b) + h • c

set_option maxHeartbeats 2000000 in
/-- The seven weighted forms from (2.3), multiplied by an arbitrary scalar. -/
theorem square_two_heights (a b c : V) (d s t : ℝ) (hst : s ≠ t) :
    HasLength (fun x => d * (lin a x ^ 2 + lin b x ^ 2 - s*t * lin c x ^ 2)^2) 7 := by
  let w := d*s / (s-t) / 18
  let v := -d*t / (s-t) / 18
  let u := d * ((s*t)^2 + s*t*(s^2 + s*t + t^2)/6)
  refine ⟨![w, w, w, v, v, v, u],
    ![lift₁ a c t, lift₂ a b c t, lift₃ a b c t,
      lift₁ a c s, lift₂ a b c s, lift₃ a b c s, c], ?_⟩
  intro x
  have hy : (Real.sqrt 3 * lin b x)^2 / 3 = lin b x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have h := two_heights (lin a x) (Real.sqrt 3 * lin b x) (lin c x) s t hst
  rw [hy] at h
  change d * (lin a x ^ 2 + lin b x ^ 2 - s*t * lin c x ^ 2)^2 = _
  rw [h]
  have linNeg (q : V) : lin (-q) x = -lin q x := by
    simp only [lin, Pi.neg_apply]
    ring
  simp [Fin.sum_univ_succ, lift₁, lift₂, lift₃, lin_add, lin_smul, linNeg, average, w, v, u]
  ring

/-- The diagonal case of Lemma 2.7. Choose distinct s,t with −st = r. -/
theorem square_diagonal (a b c : V) (d r : ℝ) :
    HasLength (fun x => d * (lin a x ^ 2 + lin b x ^ 2 + r * lin c x ^ 2)^2) 7 := by
  obtain ⟨s, t, hst, hr⟩ : ∃ s t : ℝ, s ≠ t ∧ r = -(s*t) := by
    by_cases hr : r = -1
    · exact ⟨2, 1/2, by norm_num, by norm_num [hr]⟩
    · refine ⟨1, -r, ?_, by ring⟩
      intro h
      apply hr
      linarith
  rw [hr]
  simpa only [sub_eq_add_neg, neg_mul] using square_two_heights a b c d s t hst

end TernaryQuartics
