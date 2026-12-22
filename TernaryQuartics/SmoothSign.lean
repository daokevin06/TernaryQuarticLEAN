import TernaryQuartics.Extremum

/-!
# The sign at a smooth point of a polar Hessian

Lemma 5.5. Extract the parameter from the vanishing row of the perturbed determinant. The
complementary minor and the linear factor determine its first-order term.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace TernaryQuartics.Polar
open Spectral

/-- The orientation condition (5.2) with one sign for all X. -/
def Orients (T : Polar) (e : V) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ X : V,
    0 < σ * (hessian T e X).det → 0 ≤ σ * (hessian T e (X+e)).det

private theorem limit_at_crossing (d g : ℝ → ℝ)
    (hd : Continuous d) (hg : Continuous g) (hn : d 0 ≠ 0)
    (h : ∀ s, 0 < s * d s → 0 ≤ g s) : 0 ≤ g 0 := by
  by_contra! hn₀
  have hg' : ∀ᶠ s in 𝓝 (0 : ℝ), g s < 0 :=
    Filter.Tendsto.eventually_lt_const hn₀ hg.continuousAt
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · have hd' : ∀ᶠ s in 𝓝 (0 : ℝ), d s < 0 :=
      Filter.Tendsto.eventually_lt_const h₁ hd.continuousAt
    have hl : ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0 := self_mem_nhdsWithin
    obtain ⟨s,hs,hds,hgs⟩ :=
      (hl.and ((hd'.and hg').filter_mono nhdsWithin_le_nhds)).exists
    exact (not_lt_of_ge (h s (mul_pos_of_neg_of_neg hs hds))) hgs
  · have hd' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < d s :=
      Filter.Tendsto.eventually_const_lt h₁ hd.continuousAt
    have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s,hs,hds,hgs⟩ :=
      (hr.and ((hd'.and hg').filter_mono nhdsWithin_le_nhds)).exists
    exact (not_lt_of_ge (h s (mul_pos hs hds))) hgs

private abbrev ContactMat := Matrix (Fin 3) (Fin 3) ℝ

private def extracted (A B : ContactMat) (s : ℝ) : ContactMat :=
  Matrix.of ![![B 0 0, B 0 1, B 0 2],
    ![A 1 0+s*B 1 0, A 1 1+s*B 1 1, A 1 2+s*B 1 2],
    ![A 2 0+s*B 2 0, A 2 1+s*B 2 1, A 2 2+s*B 2 2]]

private theorem crossing_matrix (A B : ContactMat) (σ : ℝ) (hs : σ ≠ 0)
    (hr : ∀ i, A 0 i = 0) (hc : ∀ i, A i 0 = 0)
    (hb : B 0 0 ≠ 0)
    (hm : A 1 1*A 2 2 - A 1 2*A 2 1 ≠ 0)
    (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ s : ℝ, 0 < σ * (A + s • B).det → 0 ≤ g s) : 0 ≤ g 0 := by
  let d := fun s => σ * (extracted A B s).det
  have hd : Continuous d := by
    unfold d
    simp [Matrix.det_fin_three, extracted]
    fun_prop
  have hd0 : d 0 = σ * (B 0 0 * (A 1 1*A 2 2 - A 1 2*A 2 1)) := by
    simp [d, extracted, Matrix.det_fin_three, hc, hs]
    ring
  have hd' : d 0 ≠ 0 := by
    rw [hd0]
    exact mul_ne_zero hs (mul_ne_zero hb hm)
  apply limit_at_crossing d g hd hg hd'
  intro s hpos
  apply h s
  have he : σ * (A + s • B).det = s * d s := by
    simp [Matrix.det_fin_three, d, extracted, hr]
    ring
  rw [he]
  exact hpos

private theorem line_cont (T : Polar) (e u w : V) (σ : ℝ) :
    Continuous (fun s : ℝ => σ * (hessian T e (u + s • w)).det) := by
  have h : (fun s : ℝ => hessian T e (u + s • w)) =
      fun s : ℝ => hessian T e u + s • hessian T e w := by
    funext s
    simpa using hessian_pencil T e u w 1 s
  have hc : Continuous (fun s : ℝ => hessian T e (u + s • w)) := by
    rw [h]
    exact continuous_const.add (continuous_id.smul continuous_const)
  exact continuous_const.mul hc.matrix_det

/-- The complementary minor at u, with p in the radical. -/
def smoothMinor (T : Polar) (u n e : V) : ℝ :=
  T.val e u u u * T.val e u n n - T.val e u u n ^ 2

set_option maxHeartbeats 1000000 in
private theorem oriented_nonneg (T : Polar) (e p u n w : V) (σ t : ℝ)
    (hs : σ ≠ 0) (ht : t ≠ 0)
    (ho : ∀ X : V, 0 < σ * (hessian T e X).det → 0 ≤ σ * (hessian T e (X+e)).det)
    (hz : ∀ v, T.val e u p v = 0)
    (hm : T.smoothMinor u n e ≠ 0) (hw : T.val e w p p ≠ 0) :
    0 ≤ σ * (hessian T e (e + t • u)).det := by
  let C := columns p u n
  let A := t • (Cᵀ * hessian T e u * C)
  let B := Cᵀ * hessian T e w * C
  have hr (i : Fin 3) : A 0 i = 0 := by
    change t * ((columns p u n)ᵀ * hessian T e u * columns p u n) 0 i = 0
    rw [gram_entry]
    change t * T.val e u _ p = 0
    rw [T.swap₃, hz, mul_zero]
  have hc (i : Fin 3) : A i 0 = 0 := by
    change t * ((columns p u n)ᵀ * hessian T e u * columns p u n) i 0 = 0
    rw [gram_entry]
    change t * T.val e u p _ = 0
    rw [hz, mul_zero]
  have hb : B 0 0 ≠ 0 := by
    unfold B C
    rw [gram_entry]
    exact hw
  have hminor : A 1 1*A 2 2 - A 1 2*A 2 1 ≠ 0 := by
    have he : A 1 1*A 2 2 - A 1 2*A 2 1 = t^2 * T.smoothMinor u n e := by
      simp [A, C, gram_entry, smoothMinor, T.swap₃ e u n u]
      ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ ht) hm
  let g := fun s : ℝ => σ * (hessian T e ((e+t • u) + s • w)).det
  have result : 0 ≤ g 0 := by
    apply crossing_matrix A B σ hs hr hc hb hminor g (line_cont T e (e+t • u) w σ)
    intro s hpos
    have he : A+s • B = Cᵀ * hessian T e (t • u + s • w) * C := by
      simp only [A, B, hessian_pencil, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hpos
    have hsign : 0 < C.det^2 * (σ * (hessian T e (t • u + s • w)).det) := by
      rw [show C.det^2 * (σ * (hessian T e (t • u + s • w)).det) =
        σ * (C.det * (hessian T e (t • u + s • w)).det * C.det) by ring]
      exact hpos
    have h := ho _ (pos_of_mul_pos_right hsign (sq_nonneg C.det))
    unfold g
    rw [add_assoc, add_comm e]
    exact h
  simpa [g] using result

/-- Lemma 5.5. A nonzero minor and a transverse perturbation give one weak sign on the
translated line. -/
theorem oneSign_of_smooth (T : Polar) (e p u n w : V) (ho : T.Orients e)
    (hz : ∀ v, T.val e u p v = 0)
    (hm : T.smoothMinor u n e ≠ 0) (hw : T.val e w p p ≠ 0) :
    OneSign (fun t : ℝ => (hessian T e (e+t • u)).det) := by
  obtain ⟨σ,hσ,h⟩ := ho
  have hs : σ ≠ 0 := by
    rcases hσ with rfl | rfl
    all_goals norm_num
  have hnonneg (t : ℝ) : 0 ≤ σ * (hessian T e (e + t • u)).det := by
    by_cases ht : t = 0
    · subst t
      by_contra! hneg
      have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), σ * (hessian T e (e + s • u)).det < 0 :=
        Filter.Tendsto.eventually_lt_const hneg (line_cont T e e u σ).continuousAt
      have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
      obtain ⟨s, hpos, hnegative⟩ :=
        (hr.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
      exact (not_lt_of_ge (oriented_nonneg T e p u n w σ s hs hpos.ne' h hz hm hw)) hnegative
    exact oriented_nonneg T e p u n w σ t hs ht h hz hm hw
  rcases hσ with rfl | rfl
  · exact Or.inl (fun t => by simpa using hnonneg t)
  · exact Or.inr (fun t => by simpa using hnonneg t)

end TernaryQuartics.Polar
