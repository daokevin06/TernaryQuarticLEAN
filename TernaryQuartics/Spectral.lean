import TernaryQuartics.Polar

/-!
# Extracting the cubes from a real eigenbasis

Lemma 4.2. In the normalized eigenbasis subtract the first three cubes from the fixed polar.
The residual trilinear form kills a and k, leaving only the transverse cube.
-/

noncomputable section
namespace TernaryQuartics.Spectral

/-- Subtract the symmetric trilinear forms of the first three cubes. -/
private def residual (T : Polar) (e : V) (L : Fin 3 → V) (c : Fin 3 → ℝ)
    (u v w : V) : ℝ :=
  T.val e u v w - ∑ i, c i * lin (L i) u * lin (L i) v * lin (L i) w

private theorem residual_add (T : Polar) (e : V) (L : Fin 3 → V) (c : Fin 3 → ℝ)
    (x y v w : V) :
    residual T e L c (x + y) v w = residual T e L c x v w + residual T e L c y v w := by
  unfold residual
  rw [T.add₂, sub_add_sub_comm, ← Finset.sum_add_distrib]
  apply congrArg (fun t => T.val e x v w + T.val e y v w - t)
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [lin, Pi.add_apply]
  ring

private theorem residual_scale (T : Polar) (e : V) (L : Fin 3 → V) (c : Fin 3 → ℝ)
    (r : ℝ) (x v w : V) :
    residual T e L c (r • x) v w = r * residual T e L c x v w := by
  unfold residual
  rw [T.smul₂, mul_sub, Finset.mul_sum]
  apply congrArg (fun t => r * T.val e x v w - t)
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [lin, Pi.smul_apply, smul_eq_mul]
  ring

private theorem residual_cycle (T : Polar) (e : V) (L : Fin 3 → V) (c : Fin 3 → ℝ)
    (u v w : V) :
    residual T e L c u v w = residual T e L c w u v := by
  unfold residual
  rw [T.swap₃ e u v w, T.swap₂ e u w v]
  apply congrArg (fun t => T.val e w u v - t)
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private theorem residual_diagonal (T : Polar) (e : V) (L : Fin 3 → V) (c : Fin 3 → ℝ)
    (x : V) :
    residual T e L c x x x = T.cubic e x - ∑ i, c i * (lin (L i) x)^3 := by
  unfold residual
  apply congrArg (fun t => T.cubic e x - t)
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Vanishing of both derivatives leaves a single transverse cube. -/
private theorem transverse_cube (T : Polar) (e a k n z : V)
    (L : Fin 3 → V) (c : Fin 3 → ℝ)
    (frame : ∀ x : V, ∃ r s : ℝ, x = r • a + s • k + lin z x • n)
    (ha : ∀ y w, residual T e L c a y w = 0)
    (hk : ∀ y w, residual T e L c k y w = 0) (x : V) :
    residual T e L c x x x = residual T e L c n n n * (lin z x)^3 := by
  have first (u y w : V) :
      residual T e L c u y w = lin z u * residual T e L c n y w := by
    obtain ⟨r, s, hu⟩ := frame u
    calc
      residual T e L c u y w = residual T e L c (r • a + s • k + lin z u • n) y w :=
        congrArg (fun v => residual T e L c v y w) hu
      _ = lin z u * residual T e L c n y w := by
        simp only [residual_add, residual_scale, ha, hk, mul_zero, zero_add]
  rw [first x x x, residual_cycle T e L c n x x, first x n x,
    residual_cycle T e L c n n x, first x n n]
  ring

private theorem expand_basis (T : Polar) (e : V) (v L : Fin 3 → V)
    (basis : ∀ x, x = ∑ i, lin (L i) x • v i) (u x y : V) :
    T.val e u x y = ∑ i, lin (L i) x * T.val e u (v i) y := by
  calc
    T.val e u x y = T.val e u (∑ i, lin (L i) x • v i) y :=
      congrArg (fun w => T.val e u w y) (basis x)
    _ = ∑ i, lin (L i) x * T.val e u (v i) y := by
      simp [Fin.sum_univ_succ, T.add₃, T.smul₃]

/-- Lemma 4.2. With Lᵢ(a) = 1 the residual trilinear form contributes a single cube in the
transverse coordinate. -/
theorem cubes (T : Polar) (e a k n z : V)
    (v L : Fin 3 → V) (lam : Fin 3 → ℝ)
    (basis : ∀ x, x = ∑ i, lin (L i) x • v i)
    (frame : ∀ x : V, ∃ r s : ℝ, x = r • a + s • k + lin z x • n)
    (distinct : Function.Injective lam)
    (eigen : ∀ i y, T.val e k (v i) y = lam i * T.val e a (v i) y)
    (ha : ∀ i, lin (L i) a = 1) (hk : ∀ i, lin (L i) k = lam i) (x : V) :
    T.cubic e x = (∑ i, T.val e a (v i) (v i) * (lin (L i) x)^3) +
      (T.cubic e n - ∑ i, T.val e a (v i) (v i) * (lin (L i) n)^3) * (lin z x)^3 := by
  -- Swapping i and j multiplies the same pairing by two distinct eigenvalues.
  have ortho (i j : Fin 3) (hij : i ≠ j) : T.val e a (v i) (v j) = 0 := by
    have h : (lam i - lam j) * T.val e a (v i) (v j) = 0 := by
      rw [sub_mul, ← eigen i (v j), T.swap₃ e k (v i) (v j),
        eigen j (v i), T.swap₃ e a (v j) (v i), sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun h => hij (distinct h)))
  let c : Fin 3 → ℝ := fun i => T.val e a (v i) (v i)
  have row (i : Fin 3) (y : V) : T.val e a (v i) y = lin (L i) y * c i := by
    rw [T.swap₃ e a (v i) y, expand_basis T e v L basis a y (v i)]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
    intro j _ hji
    rw [ortho j i hji, mul_zero]
  -- Both slices of the polar agree with the same sum of cubes.
  have ra (y w : V) : residual T e L c a y w = 0 := by
    unfold residual
    apply sub_eq_zero.mpr
    rw [expand_basis T e v L basis a y w]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [row i w, ha i]
    ring
  have rk (y w : V) : residual T e L c k y w = 0 := by
    unfold residual
    apply sub_eq_zero.mpr
    rw [expand_basis T e v L basis k y w]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [eigen i w, row i w, hk i]
    ring
  have rem := transverse_cube T e a k n z L c frame ra rk x
  rw [residual_diagonal, residual_diagonal] at rem
  exact sub_eq_iff_eq_add'.mp rem

end TernaryQuartics.Spectral
