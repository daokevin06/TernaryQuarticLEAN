import TernaryQuartics.Basic

/-!
# The kernel calculation

Lemma 5.4 and (5.3). The coefficient of x in the oriented determinant is a nonzero multiple of
yz. The translation rule forces the two transverse components of the translation to vanish.
-/

noncomputable section
namespace TernaryQuartics

/-- The matrix in Lemma 5.4 with the mutual pairing normalized to one. -/
def nodeMatrix (x y z A B C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, z, y], ![z, A, B+x], ![y, B+x, C]]

theorem node_det (x y z A B C : ℝ) :
    (nodeMatrix x y z A B C).det = (nodeMatrix 0 y z A B C).det + x*(2*y*z) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [nodeMatrix]
  ring

/-- The two affine functions cannot have opposite slopes. -/
private theorem slopes_nonnegative {A B m n : ℝ}
    (h : ∀ r : ℝ, 0 < A + r*m → 0 ≤ B + r*n) : 0 ≤ m*n := by
  have impossible : ∀ u v : ℝ, 0 < u → v < 0 →
      (∀ r : ℝ, 0 < A + r*u → 0 ≤ B + r*v) → False := by
    intro u v hu hv hs
    let t := max (-A/u) (-B/v) + 1
    have hm : max (-A/u) (-B/v) < t := lt_add_one _
    have ht := (div_lt_iff₀ hu).mp ((le_max_left _ _).trans_lt hm)
    have ht' := (div_lt_iff_of_neg hv).mp ((le_max_right _ _).trans_lt hm)
    have hh := hs t (by linarith)
    linarith
  by_contra! hmn
  rcases mul_neg_iff.mp hmn with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · exact impossible m n hm hn h
  · apply impossible (-m) (-n) (neg_pos.mpr hm) (neg_lt_zero.mpr hn)
    intro r hr
    have hh := h (-r) (by linarith)
    linarith

/-- The translation rule (5.2) in coordinates after absorbing the sign into G. -/
def Oriented (G : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ x y z, 0 < G x y z → 0 ≤ G (x+a) (y+b) (z+c)

/-- The affine slope contradiction of Lemma 5.4. No regularity assumption on G(0,y,z) is
needed. -/
theorem no_indefinite_orientation {G : ℝ → ℝ → ℝ → ℝ} {a b c k : ℝ}
    (he : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hk : k ≠ 0)
    (hG : ∀ x y z, G x y z = G 0 y z + x*(k*y*z)) :
    ¬ Oriented G a b c := by
  intro ho
  have paired (y z : ℝ) : 0 ≤ (k*y*z)*(k*(y+b)*(z+c)) := by
    apply slopes_nonnegative (A := G 0 y z)
      (B := G 0 (y+b) (z+c) + a*(k*(y+b)*(z+c)))
    intro r hr
    have hpos : 0 < G r y z := by
      rw [hG]
      exact hr
    have hh := ho r y z hpos
    rw [hG (r+a)] at hh
    linarith
  have hb : b = 0 := by
    by_contra hb
    let z := |c|+1
    have hz : 0 < z := by
      unfold z
      positivity
    have hzc : 0 < z+c := by
      unfold z
      linarith [neg_le_abs c]
    have hp := mul_pos (mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero hb))
      (mul_pos hz hzc)
    have hh := paired (-b/2) z
    have hprod : (k*(-b/2)*z)*(k*(-b/2+b)*(z+c)) =
        -(k^2*b^2*(z*(z+c)))/4 := by ring
    rw [hprod] at hh
    linarith only [hp, hh]
  have hc : c = 0 := by
    by_contra hc
    have hp := mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero hc)
    have hh := paired 1 (-c/2)
    have hprod : (k*1*(-c/2))*(k*(1+0)*(-c/2+c)) = -(k^2*c^2)/4 := by ring
    rw [hb, hprod] at hh
    linarith only [hp, hh]
  subst b
  subst c
  have ha : a ≠ 0 := by simpa using he
  let y := -a*k
  let m := k*y*1
  have hm : a*m < 0 := by
    unfold m y
    rw [show a*(k*(-a*k)*1) = -(a^2*k^2) by ring]
    exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hk))
  have hm' : m ≠ 0 := by
    intro hz
    simp [hz] at hm
  let t := -G 0 y 1 / m
  have hzero : t*m = -G 0 y 1 := div_mul_cancel₀ _ hm'
  have hline (r : ℝ) : G r y 1 = G 0 y 1 + r*m := hG r y 1
  have hpos : 0 < G (t-a/2) y 1 := by
    rw [hline]
    linarith
  have hneg := ho (t-a/2) y 1 hpos
  rw [add_zero, add_zero, hline] at hneg
  linarith

/-- The normalized matrix case of Lemma 5.4, equation (5.3) for a nonzero translation and
orientation. -/
theorem exclude_node {A B C : ℝ → ℝ → ℝ} {σ a b c : ℝ}
    (he : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hs : σ ≠ 0) :
    ¬ Oriented (fun x y z => σ * (nodeMatrix x y z (A y z) (B y z) (C y z)).det)
      a b c := by
  apply no_indefinite_orientation (k := 2*σ) he (mul_ne_zero two_ne_zero hs)
  intro x y z
  change σ * (nodeMatrix x y z (A y z) (B y z) (C y z)).det =
    σ * (nodeMatrix 0 y z (A y z) (B y z) (C y z)).det + x * (2*σ*y*z)
  rw [node_det x]
  ring

/-- The affine sign test preceding Lemma 5.1. Its slope must vanish. -/
theorem isotropic_mixed_zero (a b : ℝ)
    (h : (∀ t : ℝ, 0 ≤ a + 2*t*b) ∨ (∀ t : ℝ, a + 2*t*b ≤ 0)) : b = 0 := by
  by_contra hb
  rcases h with hp | hn
  · have h₁ := hp ((-a-1)/b)
    linarith only [h₁, hp 0, div_mul_cancel₀ (-a-1) hb]
  · have h₁ := hn ((-a+1)/b)
    linarith only [h₁, hn 0, div_mul_cancel₀ (-a+1) hb]

end TernaryQuartics
