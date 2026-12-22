import TernaryQuartics.Cyclic
import TernaryQuartics.Triangle

/-!
# Squares of arbitrary ternary quadratic forms

Lemma 2.7. The orthogonal basis theorem allows a radical. Two diagonal coefficients have the
same weak sign, so the identity at two heights applies after rescaling.
-/

noncomputable section
namespace TernaryQuartics

private theorem square_positive_pair (a b c : V) (d p q r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    HasLength (fun x => d * (p * lin a x ^ 2 + q * lin b x ^ 2 + r * lin c x ^ 2)^2) 7 := by
  simpa only [lin_smul, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq] using
    square_diagonal (Real.sqrt p • a) (Real.sqrt q • b) c d r

private def SameSign (p q : ℝ) : Prop :=
  (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)

private theorem square_pair (a b c : V) (d p q r : ℝ) (h : SameSign p q) :
    HasLength (fun x => d * (p * lin a x ^ 2 + q * lin b x ^ 2 + r * lin c x ^ 2)^2) 7 := by
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact square_positive_pair a b c d p q r hp hq
  · have eq : (fun x => d * (p * lin a x ^ 2 + q * lin b x ^ 2 + r * lin c x ^ 2)^2) =
        fun x => d * ((-p) * lin a x ^ 2 + (-q) * lin b x ^ 2 + (-r) * lin c x ^ 2)^2 := by
      funext x
      ring
    rw [eq]
    exact square_positive_pair a b c d (-p) (-q) (-r) (neg_nonneg.mpr hp) (neg_nonneg.mpr hq)

private theorem square_three (a b c : V) (d p q r : ℝ) :
    HasLength (fun x => d * (p * lin a x ^ 2 + q * lin b x ^ 2 + r * lin c x ^ 2)^2) 7 := by
  have h : SameSign p q ∨ SameSign p r ∨ SameSign q r := by
    unfold SameSign
    rcases le_total 0 p with hp | hp
    all_goals rcases le_total 0 q with hq | hq
    all_goals rcases le_total 0 r with hr | hr
    all_goals tauto
  rcases h with hpq | hpr | hqr
  · exact square_pair a b c d p q r hpq
  · simpa only [add_comm, add_assoc, add_left_comm] using square_pair a c b d p r q hpr
  · simpa only [add_comm, add_assoc, add_left_comm] using square_pair b c a d q r p hqr

/-- Lemma 2.7 for every real signature and scalar, allowing a radical. -/
theorem square_bilinear (A : LinearMap.BilinForm ℝ V) (hs : A.IsSymm) (d : ℝ) :
    HasLength (fun x => d * (A x x)^2) 7 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hs' : LinearMap.IsSymm A := ⟨fun x y => hs.eq x y⟩
  have ex := LinearMap.BilinForm.exists_orthogonal_basis (B := A) hs'
  have dim : Module.finrank ℝ V = 3 := by
    simp [V, Module.finrank_fintype_fun_eq_card]
  rw [dim] at ex
  obtain ⟨B, hB⟩ := ex
  let L := fun i => Spectral.coefficients (B.coord i)
  let w := fun i => A (B i) (B i)
  have diag (x : V) : A x x = ∑ i, w i * lin (L i) x ^ 2 := by
    have expansion : x = ∑ i, lin (L i) x • B i := by
      simp only [L, Spectral.coefficients_apply]
      exact (B.sum_repr x).symm
    calc
      _ = A (∑ i, lin (L i) x • B i) (∑ i, lin (L i) x • B i) :=
        congrArg (fun v => A v v) expansion
      _ = _ := by
        have ortho (i j : Fin 3) (h : i ≠ j) : A (B i) (B j) = 0 := @hB i j h
        simp only [Fin.sum_univ_three, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, w,
          ortho 0 1 (by decide), ortho 0 2 (by decide),
          ortho 1 0 (by decide), ortho 1 2 (by decide),
          ortho 2 0 (by decide), ortho 2 1 (by decide)]
        ring
  simp only [diag, Fin.sum_univ_three]
  exact square_three (L 0) (L 1) (L 2) d (w 0) (w 1) (w 2)

end TernaryQuartics
