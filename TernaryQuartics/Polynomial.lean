import TernaryQuartics.Main

/-!
# The maximum rank in the polynomial ring

Lemma 1.4 passes from monomials to symmetric forms and from equality of evaluations to
polynomial identities. The two clauses of Theorem 1.2 are proved in the polynomial ring.
-/

noncomputable section
namespace TernaryQuartics

abbrev TernaryPolynomial := MvPolynomial (Fin 3) ℝ

namespace Polarization

/-- Split one factor from a positive-degree ternary monomial. -/
private theorem split_factor (a b c n : ℕ) (h : a+b+c = n+1) :
    ∃ (i : Fin 3) (r s t : ℕ), r+s+t = n ∧ ∀ x : V,
      x 0^a * x 1^b * x 2^c = x i * (x 0^r * x 1^s * x 2^t) := by
  cases a with
  | succ r =>
    refine ⟨0,r,b,c,by omega,fun x => ?_⟩
    rw [pow_succ]
    ring
  | zero =>
    cases b with
    | succ s =>
      refine ⟨1,0,s,c,by omega,fun x => ?_⟩
      rw [pow_succ]
      ring
    | zero =>
      obtain ⟨t,rfl⟩ : ∃ t, c = t+1 := ⟨n,by omega⟩
      refine ⟨2,0,0,t,by omega,fun x => ?_⟩
      rw [pow_succ]
      ring

private theorem four_factors (a b c : ℕ) (h : a+b+c = 4) :
    ∃ i j k l : Fin 3, ∀ x : V, x 0^a * x 1^b * x 2^c = x i * x j * x k * x l := by
  obtain ⟨i,r,s,t,hr,hi⟩ := split_factor a b c 3 h
  obtain ⟨j,u,v,w,hu,hj⟩ := split_factor r s t 2 hr
  obtain ⟨k,p,q,m,hp,hk⟩ := split_factor u v w 1 hu
  obtain ⟨l,d,e,f,hd,hl⟩ := split_factor p q m 0 hp
  refine ⟨i,j,k,l,fun x => ?_⟩
  rw [hi, hj, hk, hl, show d = 0 by omega, show e = 0 by omega, show f = 0 by omega]
  ring

private def pair (i j : Fin 3) (u v : V) := u i * v j + u j * v i

/-- The average over all 24 permutations, grouped into six products. -/
private def sym (i j k l : Fin 3) (u v w z : V) : ℝ :=
  (pair i j u v * pair k l w z + pair i k u v * pair j l w z +
   pair i l u v * pair j k w z + pair j k u v * pair i l w z +
   pair j l u v * pair i k w z + pair k l u v * pair i j w z) / 24

set_option maxHeartbeats 1200000 in
private def product (i j k l : Fin 3) (c : ℝ) : Polar where
  val u v w z := c * sym i j k l u v w z
  add₁ := by
    intros
    simp only [sym, pair, Pi.add_apply]
    ring
  smul₁ := by
    intros
    simp only [sym, pair, Pi.smul_apply, smul_eq_mul]
    ring
  swap₁ := by
    intros
    unfold sym pair
    ring
  swap₂ := by
    intros
    unfold sym pair
    ring
  swap₃ := by
    intros
    unfold sym pair
    ring

private def plus (T U : Polar) : Polar where
  val a b c d := T.val a b c d + U.val a b c d
  add₁ := by
    intros
    rw [T.add₁, U.add₁]
    abel
  smul₁ := by
    intros
    rw [T.smul₁, U.smul₁, mul_add]
  swap₁ := by
    intros
    rw [T.swap₁, U.swap₁]
  swap₂ := by
    intros
    rw [T.swap₂, U.swap₂]
  swap₃ := by
    intros
    rw [T.swap₃, U.swap₃]

private theorem monomial (F : TernaryPolynomial) (hF : F.IsHomogeneous 4)
    (d : Fin 3 →₀ ℕ) (hd : d ∈ F.support) :
    ∃ T : Polar, ∀ x : V, F.coeff d * ∏ i, x i ^ d i = T.form x := by
  have h := hF (MvPolynomial.mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at h
  have hs : ∑ i, d i = 4 := by
    refine Eq.trans ?_ h
    symm
    apply Finset.sum_subset (Finset.subset_univ d.support)
    intro i _ hi
    exact not_not.mp (fun hn => hi (Finsupp.mem_support_iff.mpr hn))
  rw [Fin.sum_univ_three] at hs
  obtain ⟨i,j,k,l,hx⟩ := four_factors (d 0) (d 1) (d 2) hs
  refine ⟨product i j k l (F.coeff d), fun x => ?_⟩
  rw [Fin.prod_univ_three, hx]
  change _ = F.coeff d * sym i j k l x x x x
  unfold sym pair
  ring

theorem finite_sum (F : TernaryPolynomial) (hF : F.IsHomogeneous 4)
    (s : Finset (Fin 3 →₀ ℕ)) (hs : s ⊆ F.support) :
    ∃ T : Polar, ∀ x : V, (∑ d ∈ s, F.coeff d * ∏ i, x i ^ d i) = T.form x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨product 0 0 0 0 0, fun x => ?_⟩
    rw [Finset.sum_empty]
    exact (zero_mul _).symm
  | @insert d s hd ih =>
    obtain ⟨T,hT⟩ := monomial F hF d (hs (Finset.mem_insert_self _ _))
    obtain ⟨U,hU⟩ := ih (fun _ he => hs (Finset.mem_insert_of_mem he))
    refine ⟨plus T U, fun x => ?_⟩
    rw [Finset.sum_insert hd, hT, hU]
    rfl

end Polarization

/-- First assertion of Lemma 1.4. Symmetrize the four factors of each monomial and sum over
the support. -/
theorem isQuartic_of_homogeneous (F : TernaryPolynomial) (hF : F.IsHomogeneous 4) :
    IsQuartic (fun x : V => MvPolynomial.eval x F) := by
  obtain ⟨T,hT⟩ := Polarization.finite_sum F hF F.support (by exact fun _ h => h)
  exact ⟨T, funext fun x => (MvPolynomial.eval_eq' x F).trans (hT x)⟩

/-- The polynomial identity of Definition 1.1, with zero coefficients permitted. -/
def PolynomialLength (F : TernaryPolynomial) (n : ℕ) : Prop :=
  ∃ (c : Fin n → ℝ) (a : Fin n → V), F = ∑ i, MvPolynomial.C (c i) *
    (∑ j, MvPolynomial.C (a i j) * MvPolynomial.X j)^4

/-- Second assertion of Lemma 1.4. Polynomial extensionality over the infinite field ℝ gives
the reverse implication. -/
theorem polynomialLength_iff (F : TernaryPolynomial) (n : ℕ) :
    PolynomialLength F n ↔ HasLength (fun x : V => MvPolynomial.eval x F) n := by
  unfold PolynomialLength HasLength
  refine exists_congr fun c => exists_congr fun a => ?_
  rw [MvPolynomial.funext_iff]
  simp only [map_sum, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Fin.sum_univ_three, lin]

/-- Universal bound of Theorem 1.2 as an equality in ℝ[X₀,X₁,X₂]. -/
theorem polynomial_upper_bound (F : TernaryPolynomial) (hF : F.IsHomogeneous 4) :
    PolynomialLength F 7 :=
  (polynomialLength_iff F 7).mpr (upper_bound _ (isQuartic_of_homogeneous F hF))

/-- Theorem 1.2 in the polynomial ring. The existential clause uses the square W of
Proposition 3.2. -/
theorem polynomial_maximum_rank_seven :
    (∀ F : TernaryPolynomial, F.IsHomogeneous 4 → PolynomialLength F 7) ∧
      ∃ F : TernaryPolynomial, F.IsHomogeneous 4 ∧ PolynomialLength F 7 ∧
        ¬ PolynomialLength F 6 := by
  let x : Fin 3 → TernaryPolynomial := MvPolynomial.X
  let f := (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2)^2
  have hx (i : Fin 3) : (x i ^ 2).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X (R := ℝ) i).pow 2
  have hf : f.IsHomogeneous 4 := (((hx 0).add (hx 1)).sub (hx 2)).pow 2
  refine ⟨polynomial_upper_bound, f, hf, polynomial_upper_bound f hf, ?_⟩
  rw [polynomialLength_iff]
  have he : (fun z : V => MvPolynomial.eval z f) = witness := by
    funext z
    simp [f,x,witness]
  rw [he]
  exact witness_not_six

end TernaryQuartics
