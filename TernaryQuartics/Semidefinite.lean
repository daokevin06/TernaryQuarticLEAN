import TernaryQuartics.Binary
import TernaryQuartics.SmoothSign
import TernaryQuartics.Orientation

/-!
# The mixed polar along a kernel direction

Lemma 5.4. Two null directions of an indefinite mixed polar give the slope in (5.3). Equation
(5.2) then contradicts the two affine slope conditions.
-/

noncomputable section
namespace TernaryQuartics.Polar
open Spectral
open scoped Matrix

/-- Restrict to the line joining a positive and a negative vector and
solve the resulting quadratic. Its two roots have nonzero mutual pairing. -/
theorem null_pair (T : Polar) (e p : V) (h : ¬ Semi (T.B e p)) :
    ∃ u v : V, T.val e p u u = 0 ∧ T.val e p v v = 0 ∧ T.val e p u v ≠ 0 := by
  unfold Semi B at h
  push_neg at h
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := h
  have hc : 0 < -T.val e p v v := neg_pos.mpr hv
  obtain ⟨r,s,hrs,hr,hs⟩ :=
    real_nodes (-T.val e p v v) (2*T.val e p u v) (T.val e p u u) hc (by positivity)
  have expand (x y : ℝ) :
      T.val e p (u + x • v) (u + y • v) =
        T.val e p u u + (x+y)*T.val e p u v + x*y*T.val e p v v := by
    simp only [T.add₃, T.add₄, T.smul₃, T.smul₄, T.swap₃ e p v u]
    ring
  refine ⟨u + r • v, u + s • v, ?_, ?_, ?_⟩
  · rw [expand]
    linarith only [hr]
  · rw [expand]
    linarith only [hs]
  · rw [expand]
    have hpos := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hrs))
    exact ne_of_gt (by linarith only [hpos, hr, hs])

/-- Compute the Gram determinant before choosing the null directions.
The kernel condition kills its top left entry. -/
private theorem gram_at_kernel (T : Polar) (e p u v X : V)
    (hp : ∀ w, T.val e p p w = 0) :
    (columns p u v).det ^ 2 * (hessian T e X).det =
      2 * T.val e p X u * T.val e p X v * T.val e X u v -
      (T.val e p X u)^2 * T.val e X v v -
      (T.val e p X v)^2 * T.val e X u u := by
  have hz : T.val e X p p = 0 := by rw [T.swap₂, T.swap₃, hp]
  calc
    _ = ((columns p u v)ᵀ * hessian T e X * columns p u v).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    _ = _ := by
      rw [Matrix.det_fin_three]
      simp [gram_entry, hz, T.swap₃ e X u p, T.swap₃ e X v p, T.swap₃ e X v u,
        T.swap₂ e X p u, T.swap₂ e X p v]
      ring

private def direction (p u v : V) (x y z : ℝ) : V := x • p + y • u + z • v

set_option maxHeartbeats 600000 in
private theorem gram_slope (T : Polar) (e p u v : V)
    (hp : ∀ w, T.val e p p w = 0)
    (hu : T.val e p u u = 0) (hv : T.val e p v v = 0)
    (x y z : ℝ) :
    (columns p u v).det ^ 2 * (hessian T e (direction p u v x y z)).det =
      (columns p u v).det ^ 2 * (hessian T e (direction p u v 0 y z)).det +
        x * (2 * (T.val e p u v)^3 * y * z) := by
  rw [gram_at_kernel T e p u v _ hp, gram_at_kernel T e p u v _ hp]
  simp only [direction, T.add₂, T.smul₂, T.add₃, T.smul₃, hp, hu, hv, T.swap₃ e p v u]
  ring

/-- Lemma 5.4. The slope in (5.3) also shows that the three columns form a basis. -/
theorem semidefinite_of_orientation (T : Polar) (ho : ∀ e, T.Orients e) :
    T.SemidefiniteKernels := by
  intro p e hk
  have hp (w : V) : T.val e p p w = 0 := by
    rw [T.swap₁, T.swap₂]
    exact hk w
  have symm : T.B p e = T.B e p := funext fun x => funext fun y => T.swap₁ p e x y
  rw [symm]
  by_contra hbad
  obtain ⟨u,v,hu,hv,hm⟩ := null_pair T e p hbad
  have hd : (columns p u v).det ≠ 0 := by
    intro hz
    have h := gram_slope T e p u v hp hu hv 1 1 1
    simp [hz, hm] at h
  obtain ⟨a,b,c,he⟩ := span_of_frame hd e
  have he' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! hh
    rw [hh.1, hh.2.1, hh.2.2, zero_smul, zero_smul, zero_smul, zero_add, zero_add] at he
    apply hm
    simpa only [zero_smul, zero_mul, he] using T.smul₁ 0 e p u v
  obtain ⟨σ,hσ,rule⟩ := ho e
  have hs : σ ≠ 0 := by
    rcases hσ with rfl | rfl
    all_goals norm_num
  let G := fun x y z => σ * ((columns p u v).det ^ 2 *
    (hessian T e (direction p u v x y z)).det)
  have hG (x y z : ℝ) : G x y z = G 0 y z + x*(σ*2*(T.val e p u v)^3*y*z) := by
    unfold G
    rw [gram_slope T e p u v hp hu hv x y z]
    ring
  have hn : σ*2*(T.val e p u v)^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs two_ne_zero) (pow_ne_zero 3 hm)
  apply no_indefinite_orientation he' hn hG
  intro x y z hpos
  have hx : direction p u v (x+a) (y+b) (z+c) = direction p u v x y z + e := by
    unfold direction
    rw [he, add_smul, add_smul, add_smul]
    abel
  unfold G at hpos ⊢
  rw [mul_left_comm σ] at hpos
  rw [hx, mul_left_comm σ]
  exact mul_nonneg (sq_nonneg _) (rule _ (pos_of_mul_pos_right hpos (sq_nonneg _)))

end TernaryQuartics.Polar
