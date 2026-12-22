import TernaryQuartics.Spin

/-!
# Continuity of the weight-four function

Continuity in Lemma 6.3. Clip γ/(3d) to the interval [−1,1]. The correction to 8γ is d times a
bounded function of the clipped parameter, including at d = 0.
-/

noncomputable section
open Filter
open scoped ComplexConjugate Topology
namespace TernaryQuartics.Spin

private def clip (d g : ℝ) : ℝ := max (-1) (min 1 (g/(3*d)))

private def correction (s : ℝ) : ℂ :=
  4 * (((s : ℂ)^3 - 3*s) + Complex.I * ((Real.sqrt (1-s^2) : ℂ)^3))

private theorem correction_cont : Continuous correction := by
  unfold correction
  fun_prop

private theorem correction_bound :
    ∃ C : ℝ, ∀ d g, ‖correction (clip d g)‖ ≤ C := by
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    correction_cont.norm.continuousOn
  refine ⟨‖correction s‖, fun d g => hs ?_⟩
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem clipped_formula (d g : ℝ) (hd : 0 ≤ d) :
    coeff d g = (8 : ℂ)*g + (d : ℂ)*correction (clip d g) := by
  rcases hd.eq_or_lt with he | hp
  · subst d
    by_cases hg : 0 ≤ g
    · simp [coeff,hg]
    · simp [coeff,hg,le_of_not_ge hg]
  have h3 : 0 < 3*d := by positivity
  unfold coeff
  split
  next h =>
    have hi : 1 ≤ g/(3*d) := (le_div_iff₀ h3).mpr (by simpa using h)
    have hx : clip d g = 1 := by rw [clip,min_eq_left hi,max_eq_right (by norm_num)]
    rw [hx]
    norm_num [correction]
    ring
  next h =>
    split
    next k =>
      have hi : g/(3*d) ≤ -1 := (div_le_iff₀ h3).mpr (by simpa using k)
      have hx : clip d g = -1 := max_eq_left ((min_le_right _ _).trans hi)
      rw [hx]
      norm_num [correction]
      ring
    next k =>
      have hi : g/(3*d) ≤ 1 := (div_le_iff₀ h3).mpr (by simpa using le_of_not_ge h)
      have lo : -1 ≤ g/(3*d) := (le_div_iff₀ h3).mpr (by simpa using le_of_not_ge k)
      rw [clip,min_eq_right hi,max_eq_right lo]
      have he : ((↑(g/(3*d)) : ℂ)) * (3*d) = g := by
        exact_mod_cast div_mul_cancel₀ g h3.ne'
      unfold middle correction
      linear_combination 8*he

private theorem cont_coeff {X : Type*} [TopologicalSpace X] (d g : X → ℝ)
    (hd : Continuous d) (hg : Continuous g) (hn : ∀ x, 0 ≤ d x) :
    Continuous (fun x => coeff (d x) (g x)) := by
  simp_rw [fun x => clipped_formula (d x) (g x) (hn x)]
  apply Continuous.add (by fun_prop)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : d x = 0
  · obtain ⟨C,hC⟩ := correction_bound
    unfold ContinuousAt
    simp only [hx,Complex.ofReal_zero,zero_mul]
    apply squeeze_zero_norm (a := fun y => ‖(d y : ℂ)‖ * C)
    · intro y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)
    · have hc : Continuous (fun y => ‖(d y : ℂ)‖ * C) := by fun_prop
      simpa only [hx,Complex.ofReal_zero,norm_zero,zero_mul] using hc.tendsto x
  have hclip : ContinuousAt (fun y => clip (d y) (g y)) x := by
    unfold clip
    have h3 : (3 : ℝ)*d x ≠ 0 := mul_ne_zero (by norm_num) hx
    fun_prop (disch := exact h3)
  exact (Complex.continuous_ofReal.comp hd).continuousAt.mul
    (correction_cont.continuousAt.comp hclip)

private theorem cont_eval {X : Type*} [TopologicalSpace X]
    (v : X → V) (hv : Continuous v) (f : X → V → ℝ)
    (ha : ∀ x a b, f x (a+b) = f x a + f x b)
    (hs : ∀ x (c : ℝ) a, f x (c • a) = c * f x a)
    (hc : ∀ a, Continuous (fun x => f x a)) :
    Continuous (fun x => f x (v x)) := by
  let e : Fin 3 → V := fun i => Pi.single i 1
  have h (x : X) : f x (v x) = v x 0 * f x (e 0) + v x 1 * f x (e 1) + v x 2 * f x (e 2) := by
    have eq : v x = v x 0 • e 0 + v x 1 • e 1 + v x 2 • e 2 := by
      funext i
      fin_cases i
      all_goals simp [e]
    conv =>
      lhs
      rw [eq,ha,ha,hs,hs,hs]
  simp_rw [h]
  exact (((continuous_apply 0).comp hv).mul (hc (e 0)) |>.add
      (((continuous_apply 1).comp hv).mul (hc (e 1)))).add
    (((continuous_apply 2).comp hv).mul (hc (e 2)))

theorem cont_val {X : Type*} [TopologicalSpace X] (T : Polar)
    {p q r s : X → V} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x => T.val (p x) (q x) (r x) (s x)) := by
  apply cont_eval p hp (fun x a => T.val a (q x) (r x) (s x))
    (fun _ _ _ => T.add₁ _ _ _ _ _) (fun _ _ _ => T.smul₁ _ _ _ _ _)
  intro a
  apply cont_eval q hq (fun x b => T.val a b (r x) (s x))
    (fun _ _ _ => T.add₂ _ _ _ _ _) (fun _ _ _ => T.smul₂ _ _ _ _ _)
  intro b
  apply cont_eval r hr (fun x c => T.val a b c (s x))
    (fun _ _ _ => T.add₃ _ _ _ _ _) (fun _ _ _ => T.smul₃ _ _ _ _ _)
  intro c
  exact cont_eval s hs (fun _ d => T.val a b c d)
    (fun _ _ _ => T.add₄ _ _ _ _ _) (fun _ _ _ => T.smul₄ _ _ _ _ _)
    (fun _ => continuous_const)

private theorem cont_complex {X : Type*} [TopologicalSpace X] (f : X → ℂ)
    (hr : Continuous (fun x => (f x).re)) (hi : Continuous (fun x => (f x).im)) :
    Continuous f := by
  have eq : f = fun x => ((f x).re : ℂ) + ((f x).im : ℂ)*Complex.I := by
    funext x
    exact (Complex.re_add_im (f x)).symm
  rw [eq]
  exact (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)

/-- Continuity in Lemma 6.3 for every pair, including proportional vectors. -/
theorem field_cont (T : Polar) : Continuous (fun p : V × V => field T p.1 p.2) := by
  have hp : Continuous (fun x : V × V => x.1) := continuous_fst
  have hq : Continuous (fun x : V × V => x.2) := continuous_snd
  have h₀ := cont_val T hp hp hp hp
  have h₁ := cont_val T hp hp hp hq
  have h₂ := cont_val T hp hp hq hq
  have h₃ := cont_val T hp hq hq hq
  have h₄ := cont_val T hq hq hq hq
  have hg : Continuous (fun x : V × V => gamma T x.1 x.2) :=
    (continuous_const.mul ((h₀.add (continuous_const.mul h₂)).add h₄)).div_const _
  have hb : Continuous (fun x : V × V => beta T x.1 x.2) :=
    cont_complex _ ((h₀.sub h₄).div_const _) (h₁.add h₃)
  have ha : Continuous (fun x : V × V => alpha T x.1 x.2) :=
    cont_complex _ (((h₀.sub (continuous_const.mul h₂)).add h₄).div_const _)
      ((h₁.sub h₃).div_const _)
  have hc := cont_coeff _ _ ha.norm hg (fun _ => norm_nonneg _)
  unfold field
  fun_prop

end TernaryQuartics.Spin
