import TernaryQuartics.Motion
import TernaryQuartics.Alternative
import TernaryQuartics.Orientation

/-!
# Stability and failure of cyclicity

Lemma 4.3 and Lemma 4.6. The spectral condition persists along affine paths. Vanishing of the
cyclic determinant on a neighborhood then extends to the whole path.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace TernaryQuartics.Spectral

def Good (T : Polar) (e k : V) : Prop :=
  (hessian T e e).det ≠ 0 ∧
    ThreeRoots (fun s t => (hessian T e (s • e + t • k)).det)

private theorem roots_of_eigenvalues (T : Polar) (e k : V)
    (ha : (hessian T e e).det ≠ 0) (u : V) (hi : Function.Injective u)
    (hev : ∀ i, (transfer T e e k).HasEigenvalue (u i)) : Good T e k := by
  have root (i : Fin 3) : (hessian T e ((-u i) • e + (1:ℝ) • k)).det = 0 := by
    obtain ⟨v,hv⟩ := (hev i).exists_hasEigenvector
    have he := hv.apply_eq_smul
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv.2,?_⟩
    rw [hessian_pencil, one_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      ← transfer_apply T e e k ha v, he, Matrix.mulVec_smul, neg_smul, neg_add_cancel]
  refine ⟨ha, ⟨1,0,by simpa using ha⟩, -u 0,1,-u 1,1,-u 2,1,
    root 0,root 1,root 2,?_,?_,?_⟩
  all_goals
    rw [mul_one,one_mul,sub_ne_zero]
    apply mt neg_inj.mp
    exact hi.ne (by decide)

/-- Stability in Lemma 4.3 along paths whose two matrix families are continuous at zero. -/
theorem Good.stable {T : Polar} {e k : V} (h : Good T e k) (a b : ℝ → V)
    (ha : a 0 = e) (hb : b 0 = k)
    (ca : ContinuousAt (fun t => hessian T (a t) (a t)) 0)
    (cb : ContinuousAt (fun t => hessian T (a t) (b t)) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Good T (a t) (b t) := by
  let A := fun t => hessian T (a t) (a t)
  let S := fun t => (A t)⁻¹ * hessian T (a t) (b t)
  have h0 : (A 0).det ≠ 0 := by simpa only [A,ha] using h.1
  have hS : (S 0).toLin' = transfer T e e k := by simp only [transfer,S,A,ha,hb]
  have cs : ContinuousAt S 0 := (inverse_continuous A ca h0).mul cb
  obtain ⟨u,hi,hev⟩ := eigenvalues_of_trisecant T e e k h.1 h.2
  rw [← hS] at hev
  obtain ⟨v,_,_,hv⟩ := continuous_eigenvalues S cs u hi hev
  filter_upwards [hv, (det_continuous A ca).eventually_ne h0] with t ht hd
  exact roots_of_eigenvalues T _ _ hd (v t) ht.1 ht.2

theorem Good.nearby {T : Polar} {e k : V} (h : Good T e k) (w : V) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Good T (e + t • w) k := by
  apply h.stable (fun t => e + t • w) (fun _ => k) (by simp) rfl
  · have g (t : ℝ) : hessian T (e + t • w) (e + t • w) =
        (hessian T e e + t • hessian T e w) + t • (hessian T w e + t • hessian T w w) := by
      have hf (a b x : V) : hessian T (a + t • b) x = hessian T a x + t • hessian T b x := by
        simpa only [one_smul] using hessian_first T a b x 1 t
      have hk (a b x : V) : hessian T a (b + t • x) = hessian T a b + t • hessian T a x := by
        simpa only [one_smul] using hessian_pencil T a b x 1 t
      rw [hf,hk,hk]
    simp only [g]
    fun_prop
  · have g (t : ℝ) : hessian T (e + t • w) k = hessian T e k + t • hessian T w k := by
      simpa only [one_smul] using hessian_first T e w k 1 t
    simp only [g]
    fun_prop

set_option maxHeartbeats 2000000 in
/-- Second assertion of Lemma 4.6. Extend vanishing of the cyclic determinant from a
neighborhood to the whole line. -/
theorem Good.noncyclic {T : Polar} {e k : V} (h : Good T e k)
    (bad : ¬ HasLength T.form 7) (v : V) :
    ¬ Cyclic (transfer T e e v) e := by
  let b := path k v
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), Good T e (b t) := by
    apply h.stable (fun _ => e) b rfl (path_start k v) continuousAt_const
    simp only [b,path,hessian_pencil]
    fun_prop
  let D := fun t => (iterates (transfer T e e (b t)) e).det
  have van : D =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [near] with t ht
    by_contra hn
    exact bad (cyclic_seven T e (b t) ht.1 ht.2 ((cyclic_iff _ _).mpr hn))
  have hd : AnalyticOnNhd ℝ D Set.univ := by
    intro t _
    have f (t : ℝ) : iterates (transfer T e e (b t)) e =
        Matrix.of ![e,b t,transfer T e e (b t) (b t)] := by
      unfold iterates
      rw [transfer_first _ _ _ _ h.1]
    have h₀ (a b c : V) : Matrix.of ![a,b,c] 0 = a := rfl
    have h₁ (a b c : V) : Matrix.of ![a,b,c] 1 = b := rfl
    have h₂ (a b c : V) : Matrix.of ![a,b,c] 2 = c := rfl
    simp only [D,f,Matrix.det_fin_three,h₀,h₁,h₂]
    simp only [transfer,Matrix.toLin'_apply,b,path,hessian_pencil,Matrix.mul_add,
      Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hz := hd.eq_of_eventuallyEq analyticOnNhd_const van
  rw [cyclic_iff]
  exact fun hn => hn (by simpa [D,b,path] using congrFun hz 1)

end TernaryQuartics.Spectral
