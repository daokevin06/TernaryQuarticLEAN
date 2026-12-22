import TernaryQuartics.Hessian

/-!
# Choosing real roots near a simple root

Lemma 4.3. The intermediate value theorem gives roots near a simple root. Choosing a closest
real root gives continuity at zero, which is all the motion requires.
-/

noncomputable section
open Filter
open scoped Topology
namespace TernaryQuartics.Spectral

private theorem nearby_root (f : ℝ → ℝ → ℝ) (r : ℝ) (g : ℝ → ℝ)
    (horizontal : ∀ t, Continuous (f t))
    (vertical : ∀ x, ContinuousAt (fun t => f t x) 0)
    (factor : ∀ x, f 0 x = (x - r) * g x)
    (hg : ContinuousAt g r) (hn : g r ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ x, f t x = 0 ∧ dist x r < ε := by
  -- Orient both endpoint tests using the fixed, nonzero number g(r).
  have pos : ∀ᶠ x in 𝓝 r, 0 < g x * g r :=
    Filter.Tendsto.eventually_const_lt (mul_self_pos.mpr hn)
      (hg.mul (show ContinuousAt (fun _ : ℝ => g r) r from continuousAt_const))
  obtain ⟨δ, hδ, local_pos⟩ := Metric.eventually_nhds_iff.mp pos
  let d := min δ ε / 2
  have hmin : 0 < min δ ε := lt_min hδ hε
  have hd : 0 < d := half_pos hmin
  have hsmall : d < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hsmaller : d < ε := (half_lt_self hmin).trans_le (min_le_right _ _)
  have low : f 0 (r - d) * g r < 0 := by
    rw [factor, mul_assoc]
    apply mul_neg_of_neg_of_pos (by linarith only [hd])
    apply local_pos
    rw [Real.dist_eq, abs_lt]
    constructor
    all_goals linarith only [hd, hsmall]
  have high : 0 < f 0 (r + d) * g r := by
    rw [factor, mul_assoc]
    apply mul_pos (by linarith only [hd])
    apply local_pos
    rw [Real.dist_eq, abs_lt]
    constructor
    all_goals linarith only [hd, hsmall]
  have left : ∀ᶠ t in 𝓝 (0 : ℝ), f t (r - d) * g r < 0 :=
    Filter.Tendsto.eventually_lt_const low ((vertical (r-d)).mul continuousAt_const)
  have right : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t (r + d) * g r :=
    Filter.Tendsto.eventually_const_lt high ((vertical (r+d)).mul continuousAt_const)
  filter_upwards [left, right] with t hl hr
  have hc : Continuous (fun x => f t x * g r) := (horizontal t).mul continuous_const
  obtain ⟨x, ⟨hlo, hhi⟩, hx⟩ := intermediate_value_Icc
    (show r - d ≤ r + d by linarith only [hd]) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f t (r-d) * g r) (f t (r+d) * g r) from ⟨hl.le, hr.le⟩)
  refine ⟨x, (mul_eq_zero.mp hx).resolve_right hn, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  all_goals linarith only [hlo, hhi, hsmaller]

/-- The root selection in Lemma 4.3. The chosen root needs to be continuous only at zero. -/
theorem simple_root (f : ℝ → ℝ → ℝ) (r : ℝ) (g : ℝ → ℝ)
    (horizontal : ∀ t, Continuous (f t))
    (vertical : ∀ x, ContinuousAt (fun t => f t x) 0)
    (factor : ∀ x, f 0 x = (x - r) * g x)
    (hg : ContinuousAt g r) (hn : g r ≠ 0) :
    ∃ u : ℝ → ℝ, u 0 = r ∧ ContinuousAt u 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f t (u t) = 0 := by
  have closest (t : ℝ) : ∃ y, ∀ x, f t x = 0 → f t y = 0 ∧ dist y r ≤ dist x r := by
    let Z := {x | f t x = 0}
    by_cases hZ : Z.Nonempty
    · have hclosed : IsClosed Z := isClosed_eq (horizontal t) continuous_const
      obtain ⟨y, hy, heq⟩ := hclosed.exists_infDist_eq_dist hZ r
      refine ⟨y, fun x hx => ⟨hy, ?_⟩⟩
      rw [dist_comm y r, dist_comm x r, ← heq]
      exact Metric.infDist_le_dist_of_mem (show x ∈ Z from hx)
    · exact ⟨r, fun x hx => (hZ ⟨x, hx⟩).elim⟩
  choose u hu using closest
  have near := nearby_root f r g horizontal vertical factor hg hn
  have hr : f 0 r = 0 := by rw [factor, sub_self, zero_mul]
  have h0 : u 0 = r := by
    have h := (hu 0 r hr).2
    rw [dist_self] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  refine ⟨u, h0, ?_, ?_⟩
  · apply Metric.continuousAt_iff'.mpr
    intro ε hε
    filter_upwards [near ε hε] with t ht
    obtain ⟨x, hx, hdist⟩ := ht
    rw [h0]
    exact (hu t x hx).2.trans_lt hdist
  · filter_upwards [near 1 zero_lt_one] with t ht
    obtain ⟨x, hx, _⟩ := ht
    exact (hu t x hx).1


private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The distinct eigenvalues factor the cubic by a change of basis. -/
private theorem factor_det (A : Mat3) (lam : Fin 3 → ℝ) (inj : Function.Injective lam)
    (ev : ∀ i, Module.End.HasEigenvalue A.toLin' (lam i)) (x : ℝ) :
    (x • (1 : Mat3) - A).det = (x-lam 0) * (x-lam 1) * (x-lam 2) := by
  obtain ⟨B, eig⟩ := eigenbasis A.toLin' lam inj ev
  have diag : LinearMap.toMatrix B B A.toLin' = Matrix.diagonal lam := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply, eig j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      B.repr_self_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  have poly : A.charpoly = (Matrix.diagonal lam).charpoly := by
    rw [← Matrix.charpoly_toLin' A, ← LinearMap.charpoly_toMatrix A.toLin' B, diag]
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly, poly,
    Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_succ, mul_assoc]

private theorem zero_is_eigenvalue (A : Mat3) (x : ℝ) (h : (x • (1 : Mat3) - A).det = 0) :
    Module.End.HasEigenvalue A.toLin' x := by
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hker
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
  exact ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hker).symm, hv⟩

/-- Lemma 4.3. The three selected real eigenvalues are distinct near zero and continuous at
zero. -/
theorem continuous_eigenvalues (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (ha : ContinuousAt A 0) (lam : Fin 3 → ℝ) (inj : Function.Injective lam)
    (ev : ∀ i, Module.End.HasEigenvalue (A 0).toLin' (lam i)) :
    ∃ u : ℝ → Fin 3 → ℝ, u 0 = lam ∧ ContinuousAt u 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (u t) ∧
        ∀ i, Module.End.HasEigenvalue (A t).toLin' (u t i) := by
  let f := fun t x : ℝ => (x • (1 : Mat3) - A t).det
  have hc (t : ℝ) : Continuous (f t) :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hv (x : ℝ) : ContinuousAt (fun t => f t x) 0 := by
    have h : Continuous (fun M : Mat3 => (x • (1 : Mat3) - M).det) :=
      (continuous_const.sub continuous_id).matrix_det
    exact h.continuousAt.comp ha
  have local_root (i : Fin 3) : ∃ u : ℝ → ℝ, u 0 = lam i ∧ ContinuousAt u 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f t (u t) = 0 := by
    have factor (x : ℝ) : f 0 x = (x-lam 0) * (x-lam 1) * (x-lam 2) :=
      factor_det (A 0) lam inj ev x
    have hn (i j : Fin 3) (h : i ≠ j) : lam i - lam j ≠ 0 :=
      sub_ne_zero.mpr (fun e => h (inj e))
    fin_cases i
    · refine simple_root f (lam 0) (fun x => (x-lam 1) * (x-lam 2)) hc hv ?_ (by fun_prop) ?_
      · intro x
        rw [factor, mul_assoc]
      · exact mul_ne_zero (hn 0 1 (by decide)) (hn 0 2 (by decide))
    · refine simple_root f (lam 1) (fun x => (x-lam 0) * (x-lam 2)) hc hv ?_ (by fun_prop) ?_
      · intro x
        rw [factor]
        ring
      · exact mul_ne_zero (hn 1 0 (by decide)) (hn 1 2 (by decide))
    · refine simple_root f (lam 2) (fun x => (x-lam 0) * (x-lam 1)) hc hv ?_ (by fun_prop) ?_
      · intro x
        rw [factor]
        ring
      · exact mul_ne_zero (hn 2 0 (by decide)) (hn 2 1 (by decide))
  choose u hu hcont heq using local_root
  have separated (i j : Fin 3) : ∀ᶠ t in 𝓝 (0 : ℝ), u i t = u j t → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hne : u i 0 - u j 0 ≠ 0 := by
      rw [hu, hu]
      exact sub_ne_zero.mpr (fun e => h (inj e))
    have hsep : ∀ᶠ t in 𝓝 (0 : ℝ), u i t - u j t ≠ 0 :=
      ((hcont i).sub (hcont j)).eventually (eventually_ne_nhds hne)
    exact hsep.mono fun _ hn e => (hn (sub_eq_zero.mpr e)).elim
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, u i t = u j t → i = j :=
    eventually_all.mpr fun i => eventually_all.mpr (separated i)
  refine ⟨fun t i => u i t, funext hu, continuousAt_pi.mpr hcont, ?_⟩
  filter_upwards [hi, eventually_all.mpr heq] with t h₁ h₂
  exact ⟨fun {i j} => h₁ i j, fun i => zero_is_eigenvalue (A t) (u i t) (h₂ i)⟩

end TernaryQuartics.Spectral
