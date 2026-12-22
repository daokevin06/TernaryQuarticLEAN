import TernaryQuartics.Basic

/-!
# A continuous logarithm along the boundary of a disc

Lemma 6.4. Uniform continuity gives one subdivision for all radii. The successive ratios have
positive real part, so their principal logarithms sum to a continuous choice along the circle
after adding a logarithm of f(0).
-/

noncomputable section
namespace TernaryQuartics

private theorem close_ratio (f : ℂ → ℂ) (hc : Continuous f) (hn : ∀ z, f z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → dist u v < δ →
      (f u / f v) ∈ Complex.slitPlane := by
  let K := Metric.closedBall (0 : ℂ) 1
  have hk : IsCompact K := isCompact_closedBall 0 1
  have hcont : Continuous (fun p : ℂ × ℂ => f p.1 / f p.2) :=
    (hc.comp continuous_fst).div (hc.comp continuous_snd) (fun p => hn p.2)
  have huc := (hk.prod hk).uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuousOn_iff.mp huc 1 zero_lt_one
  refine ⟨δ,hd,?_⟩
  intro u v hu hv huv
  have hu' : u ∈ K := by simpa [K,Metric.mem_closedBall] using hu
  have hv' : v ∈ K := by simpa [K,Metric.mem_closedBall] using hv
  have hs : dist (u,v) (v,v) < δ := by simpa [Prod.dist_eq,hd] using huv
  have ht : dist (f u / f v) (f v / f v) < 1 :=
    h (u,v) ⟨hu',hv'⟩ (v,v) ⟨hv',hv'⟩ hs
  rw [div_self (hn v),dist_eq_norm] at ht
  have hr := (Complex.abs_re_le_norm (f u / f v - 1)).trans_lt ht
  rw [Complex.sub_re,Complex.one_re,abs_lt] at hr
  exact Or.inl (by linarith [hr.1])

/-- Lemma 6.4. Sum logarithms along each radius to obtain a logarithm on the boundary. -/
theorem boundary_log (f : ℂ → ℂ) (hc : Continuous f) (hn : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, (∀ z, ‖z‖ = 1 → ContinuousAt g z) ∧
      ∀ z, Complex.exp (g z) = f z := by
  obtain ⟨δ,hd,h⟩ := close_ratio f hc hn
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
  have hn' : 0 < (N:ℝ) := (one_div_pos.mpr hd).trans hN
  have hδ : 1 / (N:ℝ) < δ := by
    rw [div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ hd).mp hN
  let w (i : ℕ) (z : ℂ) := ((i:ℝ) / N) • z
  have cw (i : ℕ) : Continuous (w i) := continuous_const.smul continuous_id
  have bound (i : ℕ) (hi : i ≤ N) (z : ℂ) (hz : ‖z‖ = 1) : ‖w i z‖ ≤ 1 := by
    unfold w
    rw [norm_smul, hz,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one hn').mpr (by exact_mod_cast hi)
  have step (i : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : dist (w (i+1) z) (w i z) < δ := by
    have he : ((↑(i+1 : ℕ) : ℝ) / N) - (i:ℝ) / N = 1 / (N:ℝ) := by
      push_cast
      ring
    unfold w
    rw [dist_eq_norm,← sub_smul,he,norm_smul,hz,mul_one,
      Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hn')]
    exact hδ
  let d (i : ℕ) (z : ℂ) := Complex.log (f (w (i+1) z) / f (w i z))
  let g (n : ℕ) (z : ℂ) := Complex.log (f 0) + ∑ i ∈ Finset.range n, d i z
  have rec_g (n : ℕ) : g (n+1) = fun z => g n z + d n z := by
    funext z
    unfold g
    rw [Finset.sum_range_succ,add_assoc]
  have hg (n : ℕ) (z : ℂ) : Complex.exp (g n z) = f (w n z) := by
    induction n with
    | zero => simp [g,w,Complex.exp_log (hn 0)]
    | succ n ih =>
      rw [rec_g,Complex.exp_add,ih]
      unfold d
      rw [Complex.exp_log (div_ne_zero (hn _) (hn _)), mul_div_cancel₀ _ (hn _)]
  refine ⟨g N,?_,?_⟩
  · intro z hz
    have aux (n : ℕ) (hi : n ≤ N) : ContinuousAt (g n) z := by
      induction n with
      | zero =>
        simp only [g,Finset.range_zero,Finset.sum_empty,add_zero]
        exact continuousAt_const
      | succ i ih =>
        rw [rec_g]
        have hf (j : ℕ) : ContinuousAt (fun x => f (w j x)) z := (hc.comp (cw j)).continuousAt
        exact (ih (by omega)).add (((hf (i+1)).div (hf i) (hn _)).clog
          (h _ _ (bound (i+1) hi z hz) (bound i (by omega) z hz) (step i z hz)))
    exact aux N le_rfl
  · intro z
    rw [hg]
    unfold w
    rw [div_self hn'.ne',one_smul]

end TernaryQuartics
