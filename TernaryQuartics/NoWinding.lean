import TernaryQuartics.Basic

/-!
# The winding obstruction for a moving frame

Lemma 6.4. A logarithm along the closed loop returns to its initial value. The imaginary part
of the discrepancy for the eighth power changes by 16π.
-/

noncomputable section
namespace TernaryQuartics
open Complex

/-- There is no continuous logarithm on the unit circle for a nonzero
constant times the eighth power map. The intermediate value theorem
forces an imaginary discrepancy of π, which cannot exponentiate to 1. -/
theorem no_winding (c : ℂ) (hc : c ≠ 0) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ContinuousAt g z)
    (he : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (g z) = z^8 * c) : False := by
  let loop := fun t : ℝ => Complex.exp ((t : ℂ) * I)
  have norm_loop (t : ℝ) : ‖loop t‖ = 1 := by simp [loop, Complex.norm_exp]
  have cLoop : Continuous loop := by
    unfold loop
    fun_prop
  have cg : Continuous (fun t => g (loop t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hg _ (norm_loop t)).comp (f := loop) cLoop.continuousAt
  let d := fun t : ℝ => g 1 + ((8 : ℕ) : ℂ) * ((t : ℂ) * I) - g (loop t)
  have ca : Continuous (fun t : ℝ => g 1 + ((8 : ℕ) : ℂ) * ((t : ℂ) * I)) := by
    fun_prop
  have cd : Continuous (fun t => (d t).im) :=
    Complex.continuous_im.comp (ca.sub cg)
  have start : (d 0).im = 0 := by simp [d, loop]
  have back : loop (2*Real.pi) = 1 := by
    unfold loop
    push_cast
    exact Complex.exp_two_pi_mul_I
  have finish : (d (2*Real.pi)).im = 16*Real.pi := by
    simp [d, back]
    ring
  have hpi := Real.pi_pos
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show 0 ≤ 2*Real.pi by positivity)
    cd.continuousOn (show Real.pi ∈ Set.Icc (d 0).im (d (2*Real.pi)).im from
      ⟨by linarith only [hpi,start], by linarith only [hpi,finish]⟩)
  have h1 : Complex.exp (g 1) = c := by simpa using he 1 norm_one
  have hz : Complex.exp (d t) = 1 := by
    unfold d
    rw [Complex.exp_sub, Complex.exp_add, h1, Complex.exp_nat_mul,
      he _ (norm_loop t)]
    have hn : loop t ≠ 0 := Complex.exp_ne_zero _
    exact (congrArg (fun x => x / (loop t ^ 8 * c)) (mul_comm c (loop t ^ 8))).trans
      (div_self (mul_ne_zero (pow_ne_zero _ hn) hc))
  change (d t).im = Real.pi at ht
  have hlog := Complex.log_exp (x := d t) (by linarith only [ht,hpi]) ht.le
  rw [hz, Complex.log_one] at hlog
  rw [← hlog, Complex.zero_im] at ht
  exact hpi.ne ht

end TernaryQuartics
