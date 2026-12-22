import TernaryQuartics.MovingBasis
import TernaryQuartics.Reduction

/-!
# Moving the line through a cyclic trisecant

Lemma 4.4 constructs the data in (4.1) from a cyclic regular trisecant. The polar direction e
stays fixed while the plane moves.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace TernaryQuartics.Spectral

/-- Complete e, k by the third cyclic iterate and take dual coordinates. -/
private theorem moving_frame (S : Module.End ℝ V) (e k : V) (hS : S e = k)
    (hc : Cyclic S e) : ∃ f : Moving.Frame, f.e = e ∧ f.k = k := by
  let n := S (S e)
  let A := (iterates S e)ᵀ
  have det : A.det ≠ 0 := by
    rw [show A = (iterates S e)ᵀ from rfl, Matrix.det_transpose]
    exact (cyclic_iff _ _).mp hc
  have forward (v : V) : A *ᵥ v = v 0 • e + v 1 • k + v 2 • n := by
    funext i
    simp [A, n, iterates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hS]
    ring
  have backward (u : V) (i : Fin 3) : (A⁻¹ *ᵥ u) i = lin (A⁻¹ i) u := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lin, add_assoc]
  have he : A⁻¹ *ᵥ e = ![1,0,0] := by
    have h : A *ᵥ ![1,0,0] = e := by simp [forward]
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ det.isUnit, Matrix.one_mulVec]
  have hkn (r s : ℝ) : A⁻¹ *ᵥ (r • k + s • n) = ![0,r,s] := by
    have h : A *ᵥ ![0,r,s] = r • k + s • n := by simp [forward]
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ det.isUnit, Matrix.one_mulVec]
  have coords (u : V) :
      u = (lin (A⁻¹ 1) u • k + lin (A⁻¹ 2) u • n) + lin (A⁻¹ 0) u • e := by
    calc
      u = A *ᵥ (A⁻¹ *ᵥ u) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ det.isUnit, Matrix.one_mulVec]
      _ = _ := by rw [forward, backward, backward, backward, add_assoc, add_comm]
  refine ⟨⟨e, k, n, A⁻¹ 0, A⁻¹ 1, A⁻¹ 2, coords, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact (backward e 0).symm.trans (congrFun he 0)
  · exact (backward e 2).symm.trans (congrFun he 2)
  · intro r s
    exact (backward _ 0).symm.trans (congrFun (hkn r s) 0)
  · intro r s
    exact (backward _ 2).symm.trans (congrFun (hkn r s) 2)

/-- The fixed polar is examined on the moving plane with equation z + tx = 0. -/
private theorem motion (f : Moving.Frame) (t : ℝ) (u : V) :
    ∃ r s : ℝ, u = r • (f.e + (-t) • f.n) + s • f.k + lin (f.moved t) u • f.n := by
  refine ⟨lin f.x u, lin f.y u, (f.coords u).trans ?_⟩
  rw [Moving.Frame.moved, lin_add, lin_smul]
  module

private theorem weight_continuous (A : ℝ → Mat) (v : ℝ → Fin 3 → V)
    (hA : ContinuousAt A 0) (hv : ContinuousAt v 0) :
    ContinuousAt (fun t i => lin (v t i) (A t *ᵥ v t i)) 0 := by
  have h : Continuous (fun p : Mat × V => lin p.2 (p.1 *ᵥ p.2)) := by
    have hlin : Continuous (fun q : V × V => lin q.1 q.2) := by
      unfold lin
      fun_prop
    exact hlin.comp (continuous_snd.prodMk (continuous_fst.matrix_mulVec continuous_snd))
  apply continuousAt_pi.mpr
  intro i
  exact h.continuousAt.comp (hA.prodMk ((continuous_apply i).continuousAt.comp hv))

set_option maxHeartbeats 1500000 in
/-- Lemma 4.4. The coefficients in (4.1) are continuous at zero. -/
theorem moving_polar (T : Polar) (f : Moving.Frame)
    (ha : (hessian T f.e f.e).det ≠ 0)
    (roots : ThreeRoots (fun s t => (hessian T f.e (s • f.e + t • f.k)).det))
    (cyclic : Cyclic (transfer T f.e f.e f.k) f.e) :
    Nonempty (MovingPolar T) := by
  let a : ℝ → V := fun t => f.e + (-t) • f.n
  let A : ℝ → Mat := fun t => hessian T f.e (a t)
  let S : ℝ → Mat := fun t => (A t)⁻¹ * hessian T f.e f.k
  have a0 : a 0 = f.e := by simp [a]
  have hA0 : (A 0).det ≠ 0 := by simpa only [A, a0] using ha
  have hS0 : (S 0).toLin' = transfer T f.e f.e f.k := by
    simp only [transfer, S, A, a0]
  have ca : ContinuousAt a 0 := by
    unfold a
    fun_prop
  have cA : ContinuousAt A 0 := by
    have eq : A = fun t => hessian T f.e f.e + (-t) • hessian T f.e f.n := by
      funext t
      simpa only [one_smul, A, a] using hessian_pencil T f.e f.e f.n 1 (-t)
    rw [eq]
    fun_prop
  have cS : ContinuousAt S 0 := (inverse_continuous A cA hA0).mul continuousAt_const
  obtain ⟨lam, hinj, hev⟩ := eigenvalues_of_trisecant T f.e f.e f.k ha roots
  rw [← hS0] at hev cyclic
  obtain ⟨u, hu, cu, hroot⟩ := continuous_eigenvalues S cS lam hinj hev
  have hc0 : Cyclic (S 0).toLin' (a 0) := a0.symm ▸ cyclic
  have hcyc : ∀ᶠ t in 𝓝 (0 : ℝ), Cyclic (S t).toLin' (a t) := by
    have hne := (det_continuous _ (iterates_continuous S a cS ca)).eventually_ne
      ((cyclic_iff _ _).mp hc0)
    exact hne.mono fun t ht => (cyclic_iff _ _).mpr ht
  let L : ℝ → Fin 3 → V := fun t => dualRows (S t).toLin' (a t) (u t)
  let v : ℝ → Fin 3 → V := fun t => primalRows (L t)
  let c : ℝ → V := fun t i => T.val f.e (a t) (v t i) (v t i)
  let b : ℝ → ℝ := fun t => T.cubic f.e f.n - ∑ i, c t i * lin (L t i) f.n ^ 3
  have h0 := normalized _ _ _ hroot.self_of_nhds.1 hroot.self_of_nhds.2 hc0
  have cL : ContinuousAt L 0 := dual_continuous S a u cS ca cu hc0
  have cv : ContinuousAt v 0 := primal_continuous L cL h0.1
  have cc : ContinuousAt c 0 := by
    have heq : c = fun t i => lin (v t i) (A t *ᵥ v t i) := by
      funext t i
      exact hessian_eval _ _ _ _ _
    rw [heq]
    exact weight_continuous A v cA cv
  have cb : ContinuousAt b 0 := by
    have hb : Continuous (fun p : V × (Fin 3 → V) =>
        T.cubic f.e f.n - ∑ i, p.1 i * lin (p.2 i) f.n ^ 3) := by
      unfold lin
      fun_prop
    exact hb.continuousAt.comp (cc.prodMk cL)
  refine ⟨⟨f,L,c,b,cL,cc,cb,?_,?_⟩⟩
  · intro i
    rw [← a0]
    exact h0.2.2.1 i
  · filter_upwards [hroot, hcyc, (det_continuous A cA).eventually_ne hA0] with t ht hct hat
    obtain ⟨_, basis, h1, h2, heigen⟩ :=
      normalized (S t).toLin' (a t) (u t) ht.1 ht.2 hct
    have hk : (S t).toLin' (a t) = f.k := transfer_first T f.e (a t) f.k hat
    rw [hk] at h2
    have eigen (i : Fin 3) (y : V) :
        T.val f.e f.k (v t i) y = u t i * T.val f.e (a t) (v t i) y := by
      have he : transfer T f.e (a t) f.k (v t i) = u t i • v t i := heigen i
      rw [← transfer_slice T f.e (a t) f.k hat, he, T.smul₃]
    exact cubes T f.e (a t) f.k f.n (f.moved t) (v t) (L t) (u t) basis
      (motion f t) ht.1 eigen h1 h2

/-- Lemma 4.5 for a cyclic regular trisecant. -/
theorem cyclic_seven (T : Polar) (e k : V)
    (ha : (hessian T e e).det ≠ 0)
    (roots : ThreeRoots (fun s t => (hessian T e (s • e + t • k)).det))
    (cyclic : Cyclic (transfer T e e k) e) : HasLength T.form 7 := by
  obtain ⟨f,rfl,rfl⟩ := moving_frame _ e k (transfer_first T e e k ha) cyclic
  obtain ⟨p⟩ := moving_polar T f ha roots cyclic
  exact p.bound

end TernaryQuartics.Spectral
