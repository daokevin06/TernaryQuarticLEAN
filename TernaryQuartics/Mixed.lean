import TernaryQuartics.Polar
import TernaryQuartics.Binary

/-!
# A vanishing mixed polar

Proposition 2.5. Choose a basis extending the independent directions. The two binary
restrictions share the pure fourth power of the third coordinate, which is counted only once.
-/

noncomputable section
namespace TernaryQuartics

/-- The normalized coefficients of the binary restriction to a plane. -/
def Polar.restrict (T : Polar) (u v : V) : Fin 5 → ℝ :=
  ![T.form u, T.cubic v u, T.val u u v v, T.cubic u v, T.form v]

/-- Restriction also works for a dependent pair of directions. -/
theorem Polar.restrict_eq (T : Polar) (u v : V) (s t : ℝ) :
    T.form (s • u + t • v) = bin (T.restrict u v) s t := by
  have h : T.val v v u u = T.val u u v v := by
    rw [T.swap₂ v v u u, T.swap₁ v u v u, T.swap₃ u v v u, T.swap₂ u v u v]
  rw [T.line]
  simp [bin, Polar.restrict, Polar.form, Polar.cubic, T.smul₁, T.smul₂, T.smul₃, T.smul₄, h]
  ring

private def coefficients (f : V →ₗ[ℝ] ℝ) : V :=
  ![f ![1,0,0], f ![0,1,0], f ![0,0,1]]

private theorem coefficients_apply (f : V →ₗ[ℝ] ℝ) (x : V) :
    lin (coefficients f) x = f x := by
  have h : x 0 • (![1,0,0] : V) + x 1 • (![0,1,0] : V) + x 2 • (![0,0,1] : V) = x := by
    funext i
    fin_cases i
    all_goals simp
  calc
    _ = f (x 0 • (![1,0,0] : V) + x 1 • (![0,1,0] : V) + x 2 • (![0,0,1] : V)) := by
      simp only [map_add, map_smul, smul_eq_mul]
      simp [lin, coefficients, mul_comm]
    _ = f x := congrArg f h

/-- The initial basis choice in Proposition 2.5. Extend p,q and take dual coordinates. -/
theorem independent_frame (p q : V) (hpq : LinearIndependent ℝ ![p,q]) :
    ∃ n a b c : V, ∀ x : V, x = lin a x • p + lin b x • q + lin c x • n := by
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V, Module.finrank_fintype_fun_eq_card]
  obtain ⟨n, h⟩ := exists_linearIndependent_cons_of_lt_finrank hpq (by omega)
  have hi : LinearIndependent ℝ ![n,p,q] := h
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ V := by simp [hdim]
  let B := basisOfLinearIndependentOfCardEqFinrank hi hc
  have hB : ⇑B = ![n,p,q] := coe_basisOfLinearIndependentOfCardEqFinrank hi hc
  have hB0 : B 0 = n := congrFun hB 0
  have hB1 : B 1 = p := congrFun hB 1
  have hB2 : B 2 = q := congrFun hB 2
  refine ⟨n, coefficients (B.coord 1), coefficients (B.coord 2), coefficients (B.coord 0), ?_⟩
  intro x
  rw [coefficients_apply, coefficients_apply, coefficients_apply]
  have hx := (B.sum_repr x).symm
  rw [Fin.sum_univ_three, hB0, hB1, hB2, add_assoc, add_comm] at hx
  exact hx

/-- A vanishing mixed polar removes every mixed monomial at once. -/
private theorem split_form (T : Polar) (p q : V) (h : ∀ u v, T.val p q u v = 0)
    (x : V) (s t : ℝ) :
    T.form (x + s • p + t • q) =
    T.form (x + s • p) + T.form (x + t • q) - T.form x := by
  have h₂ (u v : V) : T.val q p u v = 0 := by rw [T.swap₁, h]
  have h₃ (u v : V) : T.val q u p v = 0 := by rw [T.swap₂, h₂]
  have h₄ (u v : V) : T.val q u v p = 0 := by rw [T.swap₃, h₃]
  rw [T.line (x+s • p) q t, T.line x q t]
  simp only [Polar.cubic, T.add₁, T.add₂, T.add₃, T.add₄,
    T.smul₁, T.smul₂, T.smul₃, T.smul₄, h, h₂, h₃, h₄]
  ring

/-- Proposition 2.5, including the basis choice, the splitting identity and the transfer of
the common fourth power. -/
theorem Polar.mixed_bound (T : Polar) (p q : V) (hpq : LinearIndependent ℝ ![p,q])
    (h : ∀ u v, T.val p q u v = 0) : HasLength T.form 7 := by
  obtain ⟨n,a,b,c,coords⟩ := independent_frame p q hpq
  let k : Fin 5 → ℝ := ![T.form q, T.cubic n q, T.val q q n n, T.cubic q n, 0]
  have he : T.form = fun x => bin (T.restrict p n) (lin a x) (lin c x) +
      bin k (lin b x) (lin c x) := by
    funext x
    calc
      T.form x = T.form (lin a x • p + lin b x • q + lin c x • n) :=
        congrArg T.form (coords x)
      _ = T.form (lin c x • n + lin a x • p + lin b x • q) := by
        rw [add_comm _ (lin c x • n), ← add_assoc]
      _ = _ := by
        rw [split_form T p q h, add_comm (lin c x • n) (lin a x • p),
          add_comm (lin c x • n) (lin b x • q), T.restrict_eq, T.restrict_eq]
        simp [bin, Polar.restrict, k, Polar.form, T.smul₁, T.smul₂, T.smul₃, T.smul₄]
        ring
  rw [he]
  exact mixed_seven _ _ _ _ _

end TernaryQuartics
