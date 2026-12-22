import TernaryQuartics.SimpleRoots

/-!
# Continuity of the normalized eigenbasis

Definition 4.1 and Lemma 4.4. The matrix K has rows a, Sa, S²a. Solving the three evaluation
equations determines each dual coordinate continuously at zero.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace TernaryQuartics.Spectral

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Rows of the evaluation matrix are the three cyclic iterates. -/
def iterates (S : Module.End ℝ V) (a : V) : Mat :=
  Matrix.of ![a, S a, S (S a)]

theorem cyclic_iff (S : Module.End ℝ V) (a : V) :
    Cyclic S a ↔ (iterates S a).det ≠ 0 := by
  have h (u : V) :
      (iterates S a)ᵀ *ᵥ u = u 0 • a + u 1 • S a + u 2 • S (S a) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, iterates]
    ring
  rw [← Matrix.det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro hc x
    obtain ⟨p,q,r,hx⟩ := hc x
    exact ⟨![p,q,r], (h ![p,q,r]).trans hx.symm⟩
  · intro hs x
    obtain ⟨u, hu⟩ := hs x
    exact ⟨u 0, u 1, u 2, hu.symm.trans (h u)⟩

private theorem evaluations (S : Module.End ℝ V) (a L : V) :
    iterates S a *ᵥ L = ![lin L a, lin L (S a), lin L (S (S a))] := by
  funext i
  fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, iterates, lin]
  all_goals ring

def dualRows (S : Module.End ℝ V) (a : V) (lam : V) : Fin 3 → V :=
  fun i => (iterates S a)⁻¹ *ᵥ ![1, lam i, lam i ^ 2]

def primalRows (L : Fin 3 → V) : Fin 3 → V :=
  ((Matrix.of L)⁻¹)ᵀ

/-- The linear system in Lemma 4.4 recovers the normalized eigenbasis of Lemma 4.2. -/
theorem normalized (S : Module.End ℝ V) (a lam : V)
    (hinj : Function.Injective lam) (heig : ∀ i, S.HasEigenvalue (lam i))
    (hc : Cyclic S a) :
    let L := dualRows S a lam
    let v := primalRows L
    (Matrix.of L).det ≠ 0 ∧ (∀ x, x = ∑ i, lin (L i) x • v i) ∧
    (∀ i, lin (L i) a = 1) ∧ (∀ i, lin (L i) (S a) = lam i) ∧
    (∀ i, S (v i) = lam i • v i) := by
  obtain ⟨L, v, basis, ha, hL, hv, hpair⟩ := cyclic_coordinates S a lam hinj heig hc
  have hk (i : Fin 3) : lin (L i) (S a) = lam i := by rw [hL, ha, mul_one]
  have dual : dualRows S a lam = L := by
    funext i
    have he : iterates S a *ᵥ L i = ![1, lam i, lam i ^ 2] := by
      rw [evaluations, hL i (S a), hk, ha, sq]
    rw [dualRows, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((cyclic_iff S a).mp hc).isUnit, Matrix.one_mulVec]
  have hinv : Matrix.of L * (Matrix.of v)ᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply, ← hpair]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, lin, add_assoc]
  have primal : primalRows L = v := by
    unfold primalRows
    rw [Matrix.inv_eq_right_inv hinv]
    rfl
  rw [dual]
  exact ⟨Matrix.det_ne_zero_of_right_inverse hinv, primal.symm ▸ basis, ha, hk, primal.symm ▸ hv⟩

theorem inverse_continuous (A : ℝ → Mat) (ha : ContinuousAt A 0)
    (h : (A 0).det ≠ 0) : ContinuousAt (fun t => (A t)⁻¹) 0 := by
  have hc : ContinuousAt Ring.inverse (A 0).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  exact (continuousAt_matrix_inv _ hc).comp ha

theorem det_continuous (A : ℝ → Mat) (ha : ContinuousAt A 0) :
    ContinuousAt (fun t => (A t).det) 0 :=
  (show Continuous (fun B : Mat => B.det) from continuous_id.matrix_det).continuousAt.comp ha

private theorem mv_continuous {A : ℝ → Mat} {u : ℝ → V}
    (ha : ContinuousAt A 0) (hu : ContinuousAt u 0) :
    ContinuousAt (fun t => (A t) *ᵥ u t) 0 := by
  have h : Continuous (fun p : Mat × V => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact h.continuousAt.comp (ha.prodMk hu)

theorem iterates_continuous (A : ℝ → Mat) (a : ℝ → V)
    (hA : ContinuousAt A 0) (ha : ContinuousAt a 0) :
    ContinuousAt (fun t => iterates (A t).toLin' (a t)) 0 := by
  have h : Continuous (fun p : V × V × V => Matrix.of ![p.1,p.2.1,p.2.2]) := by
    apply continuous_matrix
    intro i j
    fin_cases i
    all_goals simp
    all_goals fun_prop
  have h1 := mv_continuous hA ha
  have h2 := mv_continuous hA h1
  exact h.continuousAt.comp (ha.prodMk (h1.prodMk h2))

theorem dual_continuous (A : ℝ → Mat) (a lam : ℝ → V)
    (hA : ContinuousAt A 0) (ha : ContinuousAt a 0) (hlam : ContinuousAt lam 0)
    (hc : Cyclic (A 0).toLin' (a 0)) :
    ContinuousAt (fun t => dualRows (A t).toLin' (a t) (lam t)) 0 := by
  have hinv := inverse_continuous _ (iterates_continuous A a hA ha) ((cyclic_iff _ _).mp hc)
  have h : Continuous (fun x : ℝ => (![1,x,x^2] : V)) := by
    apply continuous_pi
    intro i
    fin_cases i
    all_goals simp
    all_goals fun_prop
  apply continuousAt_pi.mpr
  intro i
  exact mv_continuous hinv (h.continuousAt.comp ((continuous_apply i).continuousAt.comp hlam))

theorem primal_continuous (L : ℝ → Fin 3 → V) (hL : ContinuousAt L 0)
    (h : (Matrix.of (L 0)).det ≠ 0) : ContinuousAt (fun t => primalRows (L t)) 0 := by
  have ht : Continuous (fun A : Mat => Aᵀ) := continuous_id.matrix_transpose
  have hm : Continuous (fun p : Fin 3 → V => Matrix.of p) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact ht.continuousAt.comp (inverse_continuous _ (hm.continuousAt.comp hL) h)

end TernaryQuartics.Spectral
