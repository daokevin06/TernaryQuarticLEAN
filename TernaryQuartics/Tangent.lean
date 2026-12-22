import TernaryQuartics.MovingBasis
import TernaryQuartics.Rigidity

/-!
# Noncyclicity forces the polar to vanish on the tangent plane

Lemma 4.7. The cyclic determinant gives a vanishing mixed term on an orthogonal pair. The
argument includes isotropic tangent directions.
-/

noncomputable section
open scoped Matrix
namespace TernaryQuartics.Spectral

private theorem zero₃ (T : Polar) (a b d : V) : T.val a b 0 d = 0 := by
  simpa using T.smul₃ 0 a b d d

/-- The noncyclicity relation gives ⟨ek²v⟩ = 0 whenever v is
orthogonal to both e and the tangent vector k. -/
private theorem transverse (T : Polar) (e : V) (ha : (hessian T e e).det ≠ 0)
    (hf : T.form e ≠ 0) (nc : ∀ k : V, ¬ Cyclic (transfer T e e k) e)
    (k v : V) (hk : T.val e e e k = 0)
    (he : T.val e e e v = 0) (hv : T.val e e k v = 0) :
    T.val e k k v = 0 := by
  by_cases hk0 : k = 0
  · rw [hk0, zero₃]
  let S := transfer T e e k
  have first : S e = k := transfer_first T e e k ha
  have hs : (iterates S e)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    exact not_ne_iff.mp fun h => nc k ((cyclic_iff S e).mpr h)
  obtain ⟨x, hx, rel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  have comb : x 0 • e + x 1 • k + x 2 • S k = (0 : V) := by
    refine Eq.trans ?_ rel
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, iterates, first]
    ring
  have test (w : V) :
      x 0 * T.val e e e w + x 1 * T.val e e k w + x 2 * T.val e e (S k) w = 0 := by
    rw [← T.smul₃, ← T.smul₃, ← T.smul₃, ← T.add₃, ← T.add₃, comb, zero₃]
  have h₂ : x 2 ≠ 0 := by
    intro hzero
    have h := test e
    rw [T.swap₃ e e k e, hk, hzero, zero_mul, mul_zero, add_zero, add_zero] at h
    have h₀ := (mul_eq_zero.mp h).resolve_right hf
    rw [h₀, hzero, zero_smul, zero_smul, zero_add, add_zero] at comb
    have h₁ := (smul_eq_zero.mp comb).resolve_right hk0
    apply hx
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hzero
  have h := test v
  rw [he, hv, mul_zero, mul_zero, zero_add, zero_add] at h
  rw [← transfer_slice T e e k ha]
  exact (mul_eq_zero.mp h).resolve_left h₂

/-- A nonisotropic tangent k admits a nonisotropic orthogonal partner.
The two linear conditions have a nonzero common solution in dimension three.
If every solution were null, their common kernel would lie in the radical. -/
private theorem partner (T : Polar) (e k : V) (ha : (hessian T e e).det ≠ 0)
    (hf : T.form e ≠ 0) (hk : T.val e e e k = 0) (hkk : T.val e e k k ≠ 0) :
    ∃ u : V, T.val e e e u = 0 ∧ T.val e e k u = 0 ∧ T.val e e u u ≠ 0 := by
  let A := hessian T e e
  let R : Mat := Matrix.of ![A *ᵥ e, A *ᵥ k, (0 : V)]
  have hR : R.det = 0 := by simp [Matrix.det_fin_three, R]
  obtain ⟨u, hu, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hR
  have hrow (i : Fin 3) : lin u (R i) = 0 := by
    have hi := congrFun h i
    simpa [lin, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm, add_assoc] using hi
  have he : T.val e e e u = 0 := by
    rw [hessian_eval]
    exact hrow 0
  have hku : T.val e e k u = 0 := by
    rw [hessian_eval]
    exact hrow 1
  by_contra! all_null
  have radical (x : V) : T.val e e u x = 0 := by
    let r := -T.val e e e x / T.form e
    let s := -T.val e e k x / T.val e e k k
    let w := x + r • e + s • k
    have hw : T.val e e e w = 0 := by
      unfold w
      rw [T.add₄, T.add₄, T.smul₄, T.smul₄, hk]
      have hr : r * T.val e e e e = - T.val e e e x := div_mul_cancel₀ _ hf
      rw [hr, add_neg_cancel, mul_zero, add_zero]
    have hkw : T.val e e k w = 0 := by
      unfold w s
      rw [T.add₄, T.add₄, T.smul₄, T.smul₄, T.swap₃ e e k e, hk,
        div_mul_cancel₀ _ hkk, mul_zero, add_zero, add_neg_cancel]
    have hu0 := all_null u he hku
    have hw0 := all_null w hw hkw
    have hsum := all_null (u+w) (by rw [T.add₄, he, hw, add_zero])
      (by rw [T.add₄, hku, hkw, add_zero])
    rw [T.add₃, T.add₄ e e u u w, T.add₄ e e w u w, hu0, hw0, T.swap₃ e e w u] at hsum
    have huv : T.val e e u w = 0 := by linarith only [hsum]
    unfold w at huv
    rw [T.add₄, T.add₄, T.smul₄, T.smul₄, T.swap₃ e e u e, T.swap₃ e e u k, he, hku,
      mul_zero, mul_zero, add_zero, add_zero] at huv
    exact huv
  apply hu
  apply Matrix.eq_zero_of_mulVec_eq_zero ha
  have hr (x : V) : lin x (hessian T e e *ᵥ u) = 0 := by
    rw [← hessian_eval]
    exact radical x
  funext i
  fin_cases i
  · simpa [lin] using hr ![1,0,0]
  · simpa [lin] using hr ![0,1,0]
  · simpa [lin] using hr ![0,0,1]

/-- Lemma 4.7. The tests with k ± u remove the pure cubic terms after the mixed terms vanish.
-/
theorem noncyclic_tangent (T : Polar) (e : V) (ha : (hessian T e e).det ≠ 0)
    (hf : T.form e ≠ 0) (nc : ∀ k : V, ¬ Cyclic (transfer T e e k) e) :
    T.TangentVanishes e := by
  intro k ht
  have hk : T.val e e e k = 0 := by
    rw [T.swap₃, T.swap₂, T.swap₁]
    exact ht
  by_cases hkk : T.val e e k k = 0
  · exact transverse T e ha hf nc k k hk hk hkk
  obtain ⟨u, he, hku, huu⟩ := partner T e k ha hf hk hkk
  have huk : T.val e e u k = 0 := by rw [T.swap₃, hku]
  have h1 := transverse T e ha hf nc k u hk he hku
  have h2 := transverse T e ha hf nc u k he hk huk
  let A := T.val e e k k
  let D := T.val e e u u
  have eq (t : ℝ) : t * D * T.cubic e k - t^2 * A * T.cubic e u = 0 := by
    let w := k + t • u
    let v := (t * D) • k + (-A) • u
    have hw : T.val e e e w = 0 := by simp [w,T.add₄,T.smul₄,hk,he]
    have hv : T.val e e e v = 0 := by simp only [v,T.add₄,T.smul₄,hk,he,mul_zero,zero_add]
    have hwv : T.val e e w v = 0 := by
      simp only [w,v,T.add₃,T.add₄,T.smul₃,T.smul₄,hku,huk,A,D]
      ring
    have h := transverse T e ha hf nc w v hw hv hwv
    simp only [w,v,T.add₂,T.add₃,T.add₄,T.smul₂,T.smul₃,T.smul₄] at h
    rw [T.swap₂ e u k k, T.swap₃ e k u k, T.swap₂ e k u u, T.swap₃ e u k u,
      h1, h2] at h
    unfold Polar.cubic
    linear_combination h
  have h : D * T.cubic e k = 0 := by linarith only [eq 1, eq (-1)]
  exact (mul_eq_zero.mp h).resolve_left huu

end TernaryQuartics.Spectral
