import TernaryQuartics.Spectral

/-!
# Cyclic vectors and normalized eigenvectors

Definition 4.1 and Lemma 4.2. Each component of a cyclic vector in an eigenbasis is nonzero.
Rescaling the eigenvectors by these components normalizes all three dual coordinates at a.
-/

noncomputable section
namespace TernaryQuartics.Spectral

/-- Definition 4.1, expressed by spanning in dimension three. -/
def Cyclic (S : Module.End ℝ V) (a : V) : Prop :=
  ∀ u : V, ∃ p q r : ℝ, u = p • a + q • S a + r • S (S a)

/-- Coefficient vector of a linear functional in the ambient coordinates. -/
def coefficients (f : V →ₗ[ℝ] ℝ) : V :=
  ![f ![1,0,0], f ![0,1,0], f ![0,0,1]]

theorem coefficients_apply (f : V →ₗ[ℝ] ℝ) (x : V) :
    lin (coefficients f) x = f x := by
  have hx : x 0 • (![1,0,0] : V) + x 1 • (![0,1,0] : V) + x 2 • (![0,0,1] : V) = x := by
    funext i
    fin_cases i
    all_goals simp
  refine Eq.trans ?_ (congrArg f hx)
  simp only [map_add, map_smul, smul_eq_mul]
  simp [lin, coefficients, mul_comm]

theorem eigenbasis (S : Module.End ℝ V) (lam : Fin 3 → ℝ)
    (distinct : Function.Injective lam) (roots : ∀ i, S.HasEigenvalue (lam i)) :
    ∃ B : Module.Basis (Fin 3) ℝ V, ∀ i, S (B i) = lam i • B i := by
  choose v hv using fun i => (roots i).exists_hasEigenvector
  have independent := S.eigenvectors_linearIndependent' lam distinct v hv
  have card : Fintype.card (Fin 3) = Module.finrank ℝ V := (Module.finrank_pi (ι := Fin 3) ℝ).symm
  let B := basisOfLinearIndependentOfCardEqFinrank independent card
  have hB : (B : Fin 3 → V) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank independent card
  refine ⟨B, fun i => ?_⟩
  rw [congrFun hB i]
  exact (hv i).apply_eq_smul

/-- A dual eigenbasis coordinate intertwines S with scalar multiplication. -/
private theorem coordinate_map (S : Module.End ℝ V) (lam : Fin 3 → ℝ)
    (B : Module.Basis (Fin 3) ℝ V) (eigen : ∀ j, S (B j) = lam j • B j)
    (i : Fin 3) (x : V) : B.coord i (S x) = lam i * B.coord i x := by
  have h : (B.coord i).comp S = lam i • B.coord i := by
    apply B.ext
    intro j
    simp only [LinearMap.comp_apply, eigen, map_smul, LinearMap.smul_apply,
      smul_eq_mul, B.coord_apply, B.repr_self_apply]
    by_cases heq : j = i
    · subst j
      simp
    · simp [heq]
  exact LinearMap.congr_fun h x

/-- A zero coordinate at a would vanish on a, Sa, S²a, hence also on
the corresponding eigenvector. -/
private theorem coordinate_nonzero (S : Module.End ℝ V) (lam : Fin 3 → ℝ)
    (B : Module.Basis (Fin 3) ℝ V) (eigen : ∀ j, S (B j) = lam j • B j)
    (a : V) (cyclic : Cyclic S a) (i : Fin 3) : B.coord i a ≠ 0 := by
  intro hi
  obtain ⟨p, q, r, hu⟩ := cyclic (B i)
  have hz : B.coord i (B i) = 0 := by
    refine (congrArg (B.coord i) hu).trans ?_
    simp only [map_add, map_smul, smul_eq_mul, coordinate_map S lam B eigen,
      hi, mul_zero, zero_add]
  simp [B.coord_apply] at hz

/-- Lemma 4.2. Rescale each eigenvector so that every dual coordinate takes the value one at
a. -/
theorem cyclic_coordinates (S : Module.End ℝ V) (a : V)
    (lam : Fin 3 → ℝ) (distinct : Function.Injective lam)
    (roots : ∀ i, S.HasEigenvalue (lam i)) (cyclic : Cyclic S a) :
    ∃ (L v : Fin 3 → V), (∀ x, x = ∑ i, lin (L i) x • v i) ∧
      (∀ i, lin (L i) a = 1) ∧ (∀ i x, lin (L i) (S x) = lam i * lin (L i) x) ∧
      (∀ i, S (v i) = lam i • v i) ∧
      (∀ i j, lin (L i) (v j) = if i = j then 1 else 0) := by
  obtain ⟨B, eig⟩ := eigenbasis S lam distinct roots
  have nz := coordinate_nonzero S lam B eig a cyclic
  -- vᵢ is the projection of a onto the i-th eigenspace.
  let v : Fin 3 → V := fun i => B.coord i a • B i
  let L : Fin 3 → V := fun i => (B.coord i a)⁻¹ • coefficients (B.coord i)
  have coord (i : Fin 3) (x : V) : lin (L i) x = (B.coord i a)⁻¹ * B.coord i x := by
    rw [show L i = (B.coord i a)⁻¹ • coefficients (B.coord i) from rfl,
      lin_smul, coefficients_apply]
  have basis (x : V) : x = ∑ i, lin (L i) x • v i := by
    calc
      x = ∑ i, B.coord i x • B i := (B.sum_repr x).symm
      _ = ∑ i, lin (L i) x • v i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        change B.coord i x • B i = lin (L i) x • (B.coord i a • B i)
        rw [coord, smul_smul, mul_right_comm, inv_mul_cancel₀ (nz i), one_mul]
  have ha (i : Fin 3) : lin (L i) a = 1 := by
    rw [coord, inv_mul_cancel₀ (nz i)]
  refine ⟨L, v, basis, ha, ?_, ?_, ?_⟩
  · intro i x
    rw [coord, coord, coordinate_map S lam B eig, mul_left_comm]
  · intro i
    change S (B.coord i a • B i) = lam i • (B.coord i a • B i)
    rw [map_smul, eig i, smul_comm]
  · intro i j
    rw [coord]
    simp only [v, map_smul, B.coord_apply]
    by_cases h : i = j
    · subst j
      simpa [B.coord_apply] using inv_mul_cancel₀ (nz i)
    · simp [h]

/-- Lemma 4.2 with B(e,a)S = B(e,k) and Sa = k. Evaluating at n gives the last weight. -/
theorem cyclic_cubes (T : Polar) (e a k n z : V) (S : Module.End ℝ V)
    (lam : Fin 3 → ℝ) (distinct : Function.Injective lam)
    (roots : ∀ i, S.HasEigenvalue (lam i))
    (sa : S a = k) (slice : ∀ x y, T.val e a (S x) y = T.val e k x y)
    (cyclic : Cyclic S a)
    (frame : ∀ x : V, ∃ r s : ℝ, x = r • a + s • k + lin z x • n) :
    ∃ (L : Fin 3 → V) (c : Fin 3 → ℝ),
      (∀ i, lin (L i) a = 1) ∧ (∀ i, lin (L i) k = lam i) ∧
      ∀ x, T.cubic e x = (∑ i, c i * (lin (L i) x)^3) +
        (T.cubic e n - ∑ i, c i * (lin (L i) n)^3) * (lin z x)^3 := by
  obtain ⟨L, v, basis, ha, hL, hv, _⟩ := cyclic_coordinates S a lam distinct roots cyclic
  have hk (i : Fin 3) : lin (L i) k = lam i := by
    rw [← sa, hL, ha, mul_one]
  have eigen (i : Fin 3) (y : V) : T.val e k (v i) y = lam i * T.val e a (v i) y := by
    rw [← slice (v i) y, hv, T.smul₃]
  exact ⟨L, fun i => T.val e a (v i) (v i), ha, hk,
    cubes T e a k n z v L lam basis frame distinct eigen ha hk⟩

end TernaryQuartics.Spectral
