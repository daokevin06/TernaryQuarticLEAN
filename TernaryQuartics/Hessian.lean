import TernaryQuartics.Cyclic
import TernaryQuartics.Geometry

/-!
# From a trisecant to a four-cube expansion

Definition 1.5 and Lemma 4.2. The pencil uses B(e,a) and B(e,k) with fixed polar direction e.
In Lemma 4.4 the first generator a can differ from e.
-/

noncomputable section
namespace TernaryQuartics.Spectral
open scoped Matrix

private def axis : Fin 3 → V := ![![1,0,0], ![0,1,0], ![0,0,1]]

private theorem decompose (x : V) :
    x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
  funext i
  fin_cases i
  all_goals simp [axis]

/-- Definition 1.5. The matrix of B(e,a), with determinant Gₑ(a), is one sixth of the Hessian
matrix of Pₑ at a. -/
def hessian (T : Polar) (e a : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => T.val e a (axis j) (axis i)

theorem hessian_pencil (T : Polar) (e a k : V) (s t : ℝ) :
    hessian T e (s • a + t • k) = s • hessian T e a + t • hessian T e k := by
  apply Matrix.ext
  intro i j
  change T.val e (s • a + t • k) (axis j) (axis i) =
    s * T.val e a (axis j) (axis i) + t * T.val e k (axis j) (axis i)
  rw [T.add₂, T.smul₂, T.smul₂]

private theorem hessian_apply (T : Polar) (e a x : V) (i : Fin 3) :
    (hessian T e a *ᵥ x) i = T.val e a x (axis i) := by
  refine Eq.trans ?_ (congrArg (fun y => T.val e a y (axis i)) (decompose x).symm)
  simp [hessian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, T.add₃, T.smul₃]
  ring

/-- Matrix evaluation, used to prove continuity of the cube weights. -/
theorem hessian_eval (T : Polar) (e a x y : V) :
    T.val e a x y = lin y (hessian T e a *ᵥ x) := by
  calc
    _ = T.val e a x (y 0 • axis 0 + y 1 • axis 1 + y 2 • axis 2) :=
      congrArg (T.val e a x) (decompose y)
    _ = _ := by simp only [lin, hessian_apply, T.add₄, T.smul₄]

/-- The operator S = B(e,a)⁻¹ B(e,k) of Lemma 4.2. -/
def transfer (T : Polar) (e a k : V) : Module.End ℝ V :=
  Matrix.toLin' ((hessian T e a)⁻¹ * hessian T e k)

theorem transfer_apply (T : Polar) (e a k : V)
    (ha : (hessian T e a).det ≠ 0) (x : V) :
    hessian T e a *ᵥ transfer T e a k x = hessian T e k *ᵥ x := by
  rw [transfer, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv_cancel_left _ _ ha.isUnit]

theorem transfer_slice (T : Polar) (e a k : V)
    (ha : (hessian T e a).det ≠ 0) (x y : V) :
    T.val e a (transfer T e a k x) y = T.val e k x y := by
  have h (i : Fin 3) : T.val e a (transfer T e a k x) (axis i) = T.val e k x (axis i) := by
    rw [← hessian_apply, ← hessian_apply, transfer_apply T e a k ha]
  rw [decompose y]
  simp only [T.add₄, T.smul₄, h]

theorem transfer_first (T : Polar) (e a k : V)
    (ha : (hessian T e a).det ≠ 0) : transfer T e a k a = k := by
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_mulVec_eq_zero ha
  rw [Matrix.mulVec_sub, transfer_apply T e a k ha]
  apply sub_eq_zero.mpr
  funext i
  rw [hessian_apply, hessian_apply, T.swap₂ e k a]

/-- A root [s:t] of the pencil with invertible first member has t ≠ 0.
Its kernel vector is an eigenvector with eigenvalue −s/t. -/
private theorem eigen_of_root (T : Polar) (e a k : V)
    (ha : (hessian T e a).det ≠ 0) {s t : ℝ}
    (root : (hessian T e (s • a + t • k)).det = 0) (nz : t = 0 → s ≠ 0) :
    t ≠ 0 ∧ (transfer T e a k).HasEigenvalue (-s/t) := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr root
  rw [hessian_pencil, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← transfer_apply T e a k ha v, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_add] at h
  have rel := Matrix.eq_zero_of_mulVec_eq_zero ha h
  have ht : t ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul, add_zero] at rel
    exact hv ((smul_eq_zero.mp rel).resolve_left (nz hzero))
  have hs : t • transfer T e a k v = (-s) • v := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, rel]
  have eigen : transfer T e a k v = (-s/t) • v := by
    calc
      _ = t⁻¹ • (t • transfer T e a k v) := by rw [inv_smul_smul₀ ht]
      _ = (-s/t) • v := by rw [hs, smul_smul, div_eq_mul_inv, mul_comm]
  refine ⟨ht, Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_⟩
  exact ⟨Module.End.mem_eigenspace_iff.mpr eigen, hv⟩

private theorem ratio_ne {s t u v : ℝ} (ht : t ≠ 0) (hv : v ≠ 0)
    (h : s*v - t*u ≠ 0) : -s/t ≠ -u/v := by
  intro eq
  have he := (div_eq_div_iff ht hv).mp eq
  apply h
  linarith only [he]

/-- Distinct real projective intersections give distinct real eigenvalues. -/
theorem eigenvalues_of_trisecant (T : Polar) (e a k : V)
    (ha : (hessian T e a).det ≠ 0)
    (roots : ThreeRoots (fun s t => (hessian T e (s • a + t • k)).det)) :
    ∃ lam : Fin 3 → ℝ, Function.Injective lam ∧
      ∀ i, (transfer T e a k).HasEigenvalue (lam i) := by
  obtain ⟨_, x, y, u, v, w, z, r₁, r₂, r₃, h₁₂, h₁₃, h₂₃⟩ := roots
  obtain ⟨hy, e₁⟩ := eigen_of_root T e a k ha r₁ (by
    intro h h'
    exact h₁₂ (by simp [h, h']))
  obtain ⟨hv, e₂⟩ := eigen_of_root T e a k ha r₂ (by
    intro h h'
    exact h₁₂ (by simp [h, h']))
  obtain ⟨hz, e₃⟩ := eigen_of_root T e a k ha r₃ (by
    intro h h'
    exact h₁₃ (by simp [h, h']))
  have ne₁₂ := ratio_ne hy hv h₁₂
  have ne₁₃ := ratio_ne hy hz h₁₃
  have ne₂₃ := ratio_ne hv hz h₂₃
  refine ⟨![-x/y, -u/v, -w/z], ?_, ?_⟩
  · intro i j
    fin_cases i
    all_goals fin_cases j
    · exact fun _ => rfl
    · exact fun h => (ne₁₂ h).elim
    · exact fun h => (ne₁₃ h).elim
    · exact fun h => (ne₁₂ h.symm).elim
    · exact fun _ => rfl
    · exact fun h => (ne₂₃ h).elim
    · exact fun h => (ne₁₃ h.symm).elim
    · exact fun h => (ne₂₃ h.symm).elim
    · exact fun _ => rfl
  · intro i
    fin_cases i
    · exact e₁
    · exact e₂
    · exact e₃

/-- Lemma 4.2 from the geometric hypotheses on the pencil and cyclic vector. -/
theorem trisecant_cubes (T : Polar) (e a k n z : V)
    (ha : (hessian T e a).det ≠ 0)
    (roots : ThreeRoots (fun s t => (hessian T e (s • a + t • k)).det))
    (cyclic : Cyclic (transfer T e a k) a)
    (frame : ∀ x : V, ∃ r s : ℝ, x = r • a + s • k + lin z x • n) :
    ∃ (L : Fin 3 → V) (c : Fin 3 → ℝ), (∀ i, lin (L i) a = 1) ∧
      ∀ x, T.cubic e x = (∑ i, c i * (lin (L i) x)^3) +
        (T.cubic e n - ∑ i, c i * (lin (L i) n)^3) * (lin z x)^3 := by
  obtain ⟨lam, inj, ev⟩ := eigenvalues_of_trisecant T e a k ha roots
  obtain ⟨L, c, hL, _, h⟩ := cyclic_cubes T e a k n z (transfer T e a k)
    lam inj ev (transfer_first T e a k ha) (transfer_slice T e a k ha) cyclic frame
  exact ⟨L, c, hL, h⟩

end TernaryQuartics.Spectral
