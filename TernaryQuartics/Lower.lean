import TernaryQuartics.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# A quartic requiring at least seven summands

Lemma 3.1 and Proposition 3.2. Test the middle polarization on six squares and verify its
inverse by multiplication. Reversing a square matrix product forces every weight to be
positive. Compare the antipolar argument of Bernardi, Blekherman and Ottaviani, Section 5.1
(arXiv:1512.01853).
-/

noncomputable section
namespace TernaryQuartics

/-- The square W of an indefinite quadratic form in Proposition 3.2 attains the bound in
Theorem 1.2. -/
def witness (x : V) : ℝ := (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) ^ 2

namespace Lower

/-- The finite difference C(x,y) in Lemma 3.1 recovers the middle polarization. -/
private def paired (x y : V) : ℝ :=
  (1 / 12 : ℝ) * (witness (x + y) + witness (x - y) -
    2 * witness x - 2 * witness y)

private theorem paired_eq (c : Fin 6 → ℝ) (a : Fin 6 → V)
    (h : ∀ x, witness x = ∑ i, c i * (lin (a i) x) ^ 4) (x y : V) :
    paired x y = ∑ i, (lin (a i) x) ^ 2 * (c i * (lin (a i) y) ^ 2) := by
  unfold paired
  rw [h (x + y), h (x - y), h x, h y]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [lin, Pi.add_apply, Pi.sub_apply]
  ring

/-- The squares of these six vectors form a basis of the symmetric square.
Invertibility is certified below by the explicit matrix product. -/
private def test : Fin 6 → V :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,0,1], ![0,1,1]]

private abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ

private theorem last_coordinate (x y z : ℝ) : (![x,y,z] : V) 2 = z := rfl

private def gram : Mat := Matrix.of fun i j => paired (test i) (test j)

/-- The displayed inverse matrix of Lemma 3.1 in the order of the six test vectors. -/
private def dual : Mat := Matrix.of ![
  ![  24/20,   9/20,  -9/20, -15/20,  15/20,      0],
  ![   9/20,  24/20,  -9/20, -15/20,      0,  15/20],
  ![  -9/20,  -9/20,  -6/20,      0,  15/20,  15/20],
  ![ -15/20, -15/20,      0,  15/20,      0,      0],
  ![  15/20,      0,  15/20,      0, -15/20,      0],
  ![      0,  15/20,  15/20,      0,      0, -15/20]]

set_option maxHeartbeats 4000000 in
private theorem gram_dual : gram * dual = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i
  all_goals fin_cases j
  all_goals
    simp [Matrix.mul_apply, Fin.sum_univ_succ, gram,
      dual, paired, witness, test, last_coordinate]
  all_goals norm_num

private def evaluations (a : Fin 6 → V) : Mat :=
  Matrix.of fun j i => (lin (a i) (test j)) ^ 2

private def weighted (c : Fin 6 → ℝ) (a : Fin 6 → V) : Mat :=
  Matrix.of fun i j => c i * (lin (a i) (test j)) ^ 2

set_option maxHeartbeats 2000000 in
/-- (3.1) multiplied by the weight of summand i. -/
private theorem diagonal (c : Fin 6 → ℝ) (a : Fin 6 → V) (i : Fin 6) :
    ((weighted c a * dual) * evaluations a) i i =
      c i * (6 / 5 * witness (a i)) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, weighted, evaluations, dual,
    test, lin, witness]
  ring

/-- Proof of Proposition 3.2. Reverse the square matrix product and compare the mixed moment.
-/
theorem impossible (c : Fin 6 → ℝ) (a : Fin 6 → V)
    (h : ∀ x, witness x = ∑ i, c i * (lin (a i) x) ^ 4) : False := by
  have factorization : evaluations a * weighted c a = gram := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    exact (paired_eq c a h (test i) (test j)).symm
  have rightInv : evaluations a * (weighted c a * dual) = 1 := by
    rw [← Matrix.mul_assoc, factorization, gram_dual]
  have leftInv : (weighted c a * dual) * evaluations a = 1 :=
    Matrix.mul_eq_one_comm.mp rightInv
  have weights : ∀ i, 0 ≤ c i := by
    intro i
    have eq := diagonal c a i
    rw [leftInv, Matrix.one_apply, if_pos rfl] at eq
    by_contra! hneg
    have hw : 0 ≤ 6 / 5 * witness (a i) := by
      unfold witness
      positivity
    exact (not_le_of_gt zero_lt_one) (eq.trans_le (mul_nonpos_of_nonpos_of_nonneg hneg.le hw))
  -- But the mixed x²z² moment is −1/3.
  have nonneg : 0 ≤ paired (test 0) (test 2) := by
    rw [paired_eq c a h]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (weights i) (sq_nonneg _))
  change 0 ≤ paired ![1,0,0] ![0,0,1] at nonneg
  norm_num [paired, witness, last_coordinate] at nonneg

end Lower

/-- The lower bound of Proposition 3.2. Padding also excludes every shorter representation. -/
theorem witness_not_six : ¬ HasLength witness 6 := by
  rintro ⟨c, a, h⟩
  exact Lower.impossible c a h

end TernaryQuartics
