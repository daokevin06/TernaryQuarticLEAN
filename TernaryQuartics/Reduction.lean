import TernaryQuartics.Integration
import TernaryQuartics.Sharpness

/-!
# From the geometric data to a seven-term decomposition

Theorem 1.6 and Lemma 4.5. Normalize the first three cube weights before integrating. The last
evaluation is t and is handled separately.
-/

noncomputable section
open Filter
open scoped Topology

namespace TernaryQuartics

/-- Case (i) of Theorem 1.6, expressed using the polarization. -/
def MixedZero (T : Polar) : Prop :=
  ∃ u v : V, LinearIndependent ℝ ![u,v] ∧ ∀ x y, T.val u v x y = 0

/-- The data of (4.1). All cubes represent the same fixed polar for parameters near zero. -/
structure MovingPolar (T : Polar) where
  frame : Moving.Frame
  L : ℝ → Fin 3 → V
  c : ℝ → Fin 3 → ℝ
  b : ℝ → ℝ
  hL : ContinuousAt L 0
  hc : ContinuousAt c 0
  hb : ContinuousAt b 0
  normalized : ∀ i, lin (L 0 i) frame.e = 1
  identity : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : V,
    T.cubic frame.e u = (∑ i, c t i * lin (L t i) u ^ 3) + b t * lin (frame.moved t) u ^ 3

/-- Divide the first three cube weights by Lᵢ(t)(e), before integrating.
No division by the last evaluation t is performed at t = 0. -/
theorem MovingPolar.bound {T : Polar} (p : MovingPolar T) : HasLength T.form 7 := by
  let d : ℝ → Fin 3 → ℝ := fun t i => p.c t i / lin (p.L t i) p.frame.e
  have he (i : Fin 3) : ContinuousAt (fun t => lin (p.L t i) p.frame.e) 0 := by
    have hf : Continuous (fun L : Fin 3 → V => lin (L i) p.frame.e) := by
      unfold lin
      fun_prop
    exact hf.continuousAt.comp p.hL
  have hne (i : Fin 3) : lin (p.L 0 i) p.frame.e ≠ 0 := by
    rw [p.normalized i]
    exact one_ne_zero
  have hd : ContinuousAt d 0 := by
    apply continuousAt_pi.mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp p.hc).div (he i) (hne i)
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, lin (p.L t i) p.frame.e ≠ 0 :=
    Filter.eventually_all.mpr fun i => (he i).eventually_ne (hne i)
  apply Moving.seven T p.frame d p.L p.b hd p.hL p.hb
  filter_upwards [p.identity, hn] with t ht ht'
  intro u
  rw [ht]
  have hweight (i : Fin 3) : d t i * lin (p.L t i) p.frame.e = p.c t i :=
    div_mul_cancel₀ _ (ht' i)
  simp only [Moving.slice, hweight]

end TernaryQuartics
