import TernaryQuartics.Polar

/-!
# The rotating triangle

Lemma 7.1. The path (1 − 2t, t(1 − t)) joins opposite points without passing through zero.
Along it the transverse incidence changes sign.
-/

noncomputable section
namespace TernaryQuartics.Polar

/-- Coordinates in the plane on which the quartic is (x²+y²)². -/
abbrev Plane := ℝ × ℝ

def planePoint (p q : V) (u : Plane) : V := u.1 • p + u.2 • q

def pair (u v : Plane) : ℝ := u.1*v.1 + u.2*v.2

/-- Case (ii) of Definition 6.1, expressed as the polarized identity (7.1). -/
def SquareSection (T : Polar) (p q : V) : Prop :=
  ∀ u v w z : Plane,
    3 * T.val (planePoint p q u) (planePoint p q v)
      (planePoint p q w) (planePoint p q z) =
    pair u v * pair w z + pair v w * pair u z + pair w u * pair v z

private def first (x y : ℝ) : Plane := (2*x, 2*y)
private def second (x y r : ℝ) : Plane := (-x-r*y, -y+r*x)
private def third (x y r : ℝ) : Plane := (-x+r*y, -y-r*x)

private theorem half_turn {g : ℝ → ℝ} (hc : Continuous g) (he : g 1 = -g 0) :
    ∃ t, g t = 0 := by
  rcases le_total (g 0) 0 with hn | hp
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨hn, by linarith⟩)
    exact ⟨t, ht⟩
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨by linarith, hp⟩)
    exact ⟨t, ht⟩

set_option maxHeartbeats 1000000 in
/-- The transverse condition is solved without a genericity assumption on T. -/
private theorem transverse_zero (T : Polar) (p q n : V) (r : ℝ) :
    ∃ x y : ℝ, 0 < x^2 + y^2 ∧
      T.val (planePoint p q (first x y))
        (planePoint p q (second x y r)) (planePoint p q (third x y r)) n = 0 := by
  let g := fun t : ℝ =>
    T.val (planePoint p q (first (1-2*t) (t*(1-t))))
      (planePoint p q (second (1-2*t) (t*(1-t)) r))
      (planePoint p q (third (1-2*t) (t*(1-t)) r)) n
  have hc : Continuous g := by
    unfold g
    simp only [planePoint, first, second, third, T.add₁, T.add₂, T.add₃,
      T.smul₁, T.smul₂, T.smul₃]
    fun_prop
  have he : g 1 = -g 0 := by
    unfold g
    simp only [planePoint, first, second, third, T.add₁, T.add₂, T.add₃,
      T.smul₁, T.smul₂, T.smul₃]
    ring
  obtain ⟨t, ht⟩ := half_turn hc he
  refine ⟨1-2*t, t*(1-t), ?_, ht⟩
  by_cases hx : 1-2*t = 0
  · have h : t = 1/2 := by linarith
    rw [h]
    norm_num
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

/-- The common squared length of the three vertices is 4d. The mutual
inner products equal -2d. These equations certify distinct directions. -/
structure TriangleData (u v w : Plane) (d : ℝ) : Prop where
  pos : 0 < d
  sum : u + v + w = 0
  uu : pair u u = 4*d
  vv : pair v v = 4*d
  ww : pair w w = 4*d
  uv : pair u v = -2*d
  vw : pair v w = -2*d
  wu : pair w u = -2*d

private theorem triangle_norms (x y r : ℝ) (hr : r^2 = 3) (hd : 0 < x^2+y^2) :
    TriangleData (first x y) (second x y r) (third x y r) (x^2+y^2) := by
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext
    all_goals simp [first, second, third]
    all_goals ring
  · simp only [pair, first]
    ring
  · simp only [pair, second]
    linear_combination (x^2+y^2) * hr
  · simp only [pair, third]
    linear_combination (x^2+y^2) * hr
  · simp only [pair, first, second]
    ring
  · simp only [pair, second, third]
    linear_combination -(x^2+y^2) * hr
  · simp only [pair, third, first]
    ring

private theorem sum_pair_zero {u v w : Plane} (h : u+v+w = 0) (z : Plane) :
    pair u z + pair v z + pair w z = 0 := by
  have h₁ : u.1 + v.1 + w.1 = 0 := congrArg Prod.fst h
  have h₂ : u.2 + v.2 + w.2 = 0 := congrArg Prod.snd h
  unfold pair
  linear_combination z.1 * h₁ + z.2 * h₂

/-- Lemma 7.1. The incidence holds both in the plane and in the transverse direction. -/
theorem rotated_triangle (T : Polar) (p q n : V) (hs : T.SquareSection p q)
    (hspan : ∀ X : V, ∃ a b c : ℝ, X = a • p + b • q + c • n) :
    ∃ (u v w : Plane) (d : ℝ), TriangleData u v w d ∧
      (∀ X : V, T.val (planePoint p q u) (planePoint p q v) (planePoint p q w) X = 0) ∧
      T.cubic (planePoint p q u) (planePoint p q v) ≠ 0 ∧
      T.cubic (planePoint p q v) (planePoint p q w) ≠ 0 ∧
      T.cubic (planePoint p q w) (planePoint p q u) ≠ 0 := by
  obtain ⟨x, y, hd, hn⟩ := T.transverse_zero p q n (Real.sqrt 3)
  let u := first x y
  let v := second x y (Real.sqrt 3)
  let w := third x y (Real.sqrt 3)
  let d := x^2+y^2
  have h : TriangleData u v w d :=
    triangle_norms x y _ (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)) hd
  have incidence (z : Plane) :
      T.val (planePoint p q u) (planePoint p q v) (planePoint p q w) (planePoint p q z) = 0 := by
    have he := hs u v w z
    rw [h.uv, h.vw, h.wu] at he
    linear_combination he / 3 - (2*d/3) * sum_pair_zero h.sum z
  have mixed (a b : Plane) (hab : pair a b = -2*d) (hbb : pair b b = 4*d) :
      T.cubic (planePoint p q a) (planePoint p q b) ≠ 0 := by
    have he := hs a b b b
    have hba : pair b a = pair a b := by
      unfold pair
      ring
    rw [hba, hab, hbb] at he
    unfold cubic
    intro hz
    rw [hz] at he
    nlinarith only [he, sq_pos_of_pos h.pos]
  refine ⟨u, v, w, d, h, ?_, mixed u v h.uv h.vv, mixed v w h.vw h.ww,
    mixed w u h.wu h.uu⟩
  intro X
  obtain ⟨a, b, c, rfl⟩ := hspan X
  rw [T.add₄, T.smul₄]
  change T.val _ _ _ (planePoint p q (a,b)) + c * T.val _ _ _ n = 0
  rw [incidence, hn, mul_zero, zero_add]

end TernaryQuartics.Polar
