import TernaryQuartics.Basic

/-!
# Binary quartics and a shared fourth power

Definition 2.1 and Lemma 2.2. A positive moment determinant supplies two distinct real
interpolation nodes. The remaining pure fourth power gives the third term in Lemma 2.3. The
shared variable in Proposition 2.5 lets us transfer a fourth power between summands.
-/

noncomputable section

namespace TernaryQuartics

set_option maxHeartbeats 1200000

/-- Definition 2.1. The coefficients include the binomial factors. -/
def bin (m : Fin 5 → ℝ) (x y : ℝ) : ℝ :=
  m 0 * x^4 + 4 * m 1 * x^3 * y + 6 * m 2 * x^2 * y^2 +
  4 * m 3 * x * y^3 + m 4 * y^4

/-- Definition 2.1. A decomposition valid for all values of both variables. -/
def BinLength (F : ℝ → ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ (c a b : Fin n → ℝ), ∀ x y : ℝ, F x y = ∑ i, c i * (a i * x + b i * y)^4

theorem BinLength.comp {F : ℝ → ℝ → ℝ} {n : ℕ} (h : BinLength F n) (a b : V) :
    HasLength (fun x => F (lin a x) (lin b x)) n := by
  obtain ⟨c, u, v, h⟩ := h
  refine ⟨c, fun i => u i • a + v i • b, fun x => ?_⟩
  simp only [lin_add, lin_smul]
  exact h (lin a x) (lin b x)

/-- Lemma 2.2. The roots of D X² − A X − B are the two interpolation nodes. -/
theorem real_nodes (D A B : ℝ) (hD : 0 < D) (hd : 0 < A^2 + 4*D*B) :
    ∃ r s : ℝ, r ≠ s ∧ D*r^2 = A*r+B ∧ D*s^2 = A*s+B := by
  let z := Real.sqrt (A^2 + 4*D*B)
  have hz : z^2 = A^2 + 4*D*B := Real.sq_sqrt hd.le
  have hpos : 0 < z := Real.sqrt_pos.2 hd
  let r := (A + z) / (2*D)
  let s := (A - z) / (2*D)
  have hden : 2*D ≠ 0 := by positivity
  have hr : 2*D*r = A+z := mul_div_cancel₀ _ hden
  have hs : 2*D*s = A-z := mul_div_cancel₀ _ hden
  refine ⟨r, s, ?_, ?_, ?_⟩
  · intro he
    rw [he] at hr
    linarith only [hr, hs, hpos]
  · apply mul_left_cancel₀ (show 4*D ≠ 0 by positivity)
    linear_combination (2*D*r-A+z) * hr + hz
  · apply mul_left_cancel₀ (show 4*D ≠ 0 by positivity)
    linear_combination (2*D*s-A-z) * hs + hz

/-- Lemma 2.2. The recurrence matches a,b,c,d at two distinct real nodes. -/
private theorem match_four (a b c d : ℝ) (hD : 0 < a*c - b^2) :
    ∃ u v r s : ℝ, u+v = a ∧ u*r+v*s = b ∧
      u*r^2+v*s^2 = c ∧ u*r^3+v*s^3 = d := by
  let D := a*c - b^2
  let A := a*d - b*c
  let B := c^2 - b*d
  change 0 < D at hD
  have hd : 0 < A^2 + 4*D*B := by
    have hid : a^2 * (A^2 + 4*D*B) = (a*A - 2*b*D)^2 + 4*D^3 := by
      dsimp [D, A, B]
      ring
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hn
    rw [hid] at h
    exact (not_lt_of_ge h) (by positivity)
  obtain ⟨r, s, hrs, hr, hs⟩ := real_nodes D A B hD hd
  let u := (b - a*s) / (r-s)
  let v := a-u
  have h0 : u+v = a := by
    dsimp [v]
    ring
  have h1 : u*r + v*s = b := by
    have hu : u * (r-s) = b - a*s := div_mul_cancel₀ _ (sub_ne_zero.mpr hrs)
    linear_combination hu + s * h0
  have h2 : u*r^2 + v*s^2 = c := by
    have hc : D*c = A*b + B*a := by
      dsimp [D, A, B]
      ring
    apply mul_left_cancel₀ hD.ne'
    linear_combination u * hr + v * hs + A * h1 + B * h0 - hc
  refine ⟨u, v, r, s, h0, h1, h2, ?_⟩
  have hd' : D*d = A*c + B*b := by
    dsimp [D, A, B]
    ring
  apply mul_left_cancel₀ hD.ne'
  linear_combination (u*r) * hr + (v*s) * hs + A * h2 + B * h1 - hd'

/-- The first two fourth powers match every coefficient except that of X⁴. -/
private theorem three_powers (a b c d e : ℝ) (hD : 0 < a*c - b^2) :
    ∃ u v r s w : ℝ, ∀ x y : ℝ,
      e*x^4 + 4*d*x^3*y + 6*c*x^2*y^2 + 4*b*x*y^3 + a*y^4 =
      u*(r*x+y)^4 + v*(s*x+y)^4 + w*x^4 := by
  obtain ⟨u, v, r, s, h0, h1, h2, h3⟩ := match_four a b c d hD
  refine ⟨u, v, r, s, e - u*r^4 - v*s^4, fun x y => ?_⟩
  linear_combination -(y^4) * h0 - (4*x*y^3) * h1 - (6*x^2*y^2) * h2 - (4*x^3*y) * h3

/-- The normalized X²Y² and XY³ coefficients after sending X to X+rY. -/
def secondMoment (m : Fin 5 → ℝ) (r : ℝ) : ℝ :=
  m 2 + 2*r*m 1 + r^2*m 0

def thirdMoment (m : Fin 5 → ℝ) (r : ℝ) : ℝ :=
  m 3 + 3*r*m 2 + 3*r^2*m 1 + r^3*m 0

/-- Lemma 2.3. The strict inequality (2.1) is affine in the shift t. -/
theorem shifted_three (m : Fin 5 → ℝ) (r t : ℝ)
    (h : secondMoment m r * (bin m r 1 + t) > (thirdMoment m r)^2) :
    BinLength (fun x y => bin m x y + t*y^4) 3 := by
  have hD : 0 < (bin m r 1 + t) * secondMoment m r - (thirdMoment m r)^2 := by
    rw [mul_comm (bin m r 1 + t)]
    exact sub_pos.mpr h
  obtain ⟨u, v, R, S, w, hp⟩ :=
    three_powers _ _ _ (m 1 + r*m 0) (m 0) hD
  refine ⟨![u,v,w], ![R,S,1], ![1-R*r,1-S*r,-r], fun x y => ?_⟩
  rw [Fin.sum_univ_three]
  change bin m x y + t*y^4 =
    u*(R*x+(1-R*r)*y)^4 + v*(S*x+(1-S*r)*y)^4 + w*(1*x + -r*y)^4
  calc
    _ = m 0*(x-r*y)^4 + 4*(m 1+r*m 0)*(x-r*y)^3*y +
        6*secondMoment m r*(x-r*y)^2*y^2 + 4*thirdMoment m r*(x-r*y)*y^3 +
        (bin m r 1+t)*y^4 := by
          unfold bin secondMoment thirdMoment
          ring
    _ = _ := by
      rw [hp (x-r*y) y]
      ring

theorem binary_three_of_pos (m : Fin 5 → ℝ) (r : ℝ)
    (h : secondMoment m r * bin m r 1 > (thirdMoment m r)^2) :
    BinLength (bin m) 3 := by
  have h' := shifted_three m r 0 (by simpa only [add_zero] using h)
  simpa only [zero_mul, add_zero] using h'

private theorem second_zero (m : Fin 5 → ℝ) (h : ¬ ∃ r : ℝ, secondMoment m r ≠ 0) :
    m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by
  push_neg at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  unfold secondMoment at h0 h1 h2
  constructor
  · linarith only [h0, h1, h2]
  constructor
  · linarith only [h0, h1, h2]
  · linarith only [h0, h1, h2]

private theorem choose_shift (m : Fin 5 → ℝ) (r : ℝ) (hr : secondMoment m r ≠ 0) :
    ∃ t : ℝ, BinLength (fun x y => bin m x y + t*y^4) 3 := by
  let t := ((thirdMoment m r)^2+1) / secondMoment m r - bin m r 1
  refine ⟨t, shifted_three m r t ?_⟩
  have hid : secondMoment m r * (bin m r 1 + t) = (thirdMoment m r)^2+1 := by
    have ht : bin m r 1 + t = ((thirdMoment m r)^2+1) / secondMoment m r := by
      dsimp [t]
      ring
    rw [ht, mul_div_cancel₀ _ hr]
  rw [hid]
  exact lt_add_one _

/-- The exceptional case of Lemma 2.3 follows from the finite difference (2.2). -/
theorem binary_cube_times (a b : ℝ) :
    BinLength (fun x y => y^3 * (a*x + b*y)) 4 := by
  refine ⟨![1/48,-1/48,-2/48,2/48], ![a,a,a,a],
    ![b+2,b-2,b+1,b-1], fun x y => ?_⟩
  rw [Fin.sum_univ_four]
  change y^3*(a*x+b*y) = 1/48*(a*x+(b+2)*y)^4 + -1/48*(a*x+(b-2)*y)^4 +
    -2/48*(a*x+(b+1)*y)^4 + 2/48*(a*x+(b-1)*y)^4
  ring

/-- Lemma 2.3. Four terms suffice even for the zero form and repeated roots. -/
theorem binary_four (m : Fin 5 → ℝ) : BinLength (bin m) 4 := by
  by_cases h : ∃ r : ℝ, secondMoment m r ≠ 0
  · obtain ⟨r, hr⟩ := h
    obtain ⟨t, c, a, b, hc⟩ := choose_shift m r hr
    refine ⟨![c 0,c 1,c 2,-t], ![a 0,a 1,a 2,0], ![b 0,b 1,b 2,1], fun x y => ?_⟩
    have he := hc x y
    rw [Fin.sum_univ_three] at he
    rw [Fin.sum_univ_four]
    change bin m x y = c 0 * (a 0*x + b 0*y)^4 + c 1 * (a 1*x + b 1*y)^4 +
      c 2 * (a 2*x + b 2*y)^4 + -t * (0*x + 1*y)^4
    linear_combination he
  · obtain ⟨h0,h1,h2⟩ := second_zero m h
    have he : bin m = (fun x y => y^3 * (4*m 3*x + m 4*y)) := by
      funext x y
      unfold bin
      rw [h0, h1, h2]
      ring
    rw [he]
    exact binary_cube_times _ _

/-- In Proposition 2.5 transfer t Z⁴ from the second binary quartic to the first. -/
private theorem transfer (m n : Fin 5 → ℝ) (a b c : V) (r : ℝ)
    (hr : secondMoment m r ≠ 0) :
    HasLength (fun x => bin m (lin a x) (lin c x) + bin n (lin b x) (lin c x)) 7 := by
  obtain ⟨t, h⟩ := choose_shift m r hr
  let k : Fin 5 → ℝ := ![n 0,n 1,n 2,n 3,n 4-t]
  have he : (fun x => bin m (lin a x) (lin c x) + bin n (lin b x) (lin c x)) =
      (fun x => (bin m (lin a x) (lin c x) + t * lin c x ^ 4) +
        bin k (lin b x) (lin c x)) := by
    funext x
    simp [k, bin]
    ring
  rw [he]
  exact (h.comp a c).add ((binary_four k).comp b c)

/-- The binary sum in Proposition 2.5. The coordinate forms may also be dependent. -/
theorem mixed_seven (m n : Fin 5 → ℝ) (a b c : V) :
    HasLength (fun x => bin m (lin a x) (lin c x) + bin n (lin b x) (lin c x)) 7 := by
  by_cases hm : ∃ r : ℝ, secondMoment m r ≠ 0
  · obtain ⟨r, hr⟩ := hm
    exact transfer m n a b c r hr
  by_cases hn : ∃ r : ℝ, secondMoment n r ≠ 0
  · obtain ⟨r, hr⟩ := hn
    have he : (fun x => bin m (lin a x) (lin c x) + bin n (lin b x) (lin c x)) =
        (fun x => bin n (lin b x) (lin c x) + bin m (lin a x) (lin c x)) :=
      funext fun _ => add_comm _ _
    rw [he]
    exact transfer n m b a c r hr
  obtain ⟨m0,m1,m2⟩ := second_zero m hm
  obtain ⟨n0,n1,n2⟩ := second_zero n hn
  let d := ((4*m 3) • a + (4*n 3) • b) + (m 4 + n 4) • c
  have he : (fun x => bin m (lin a x) (lin c x) + bin n (lin b x) (lin c x)) =
      (fun x => lin c x ^ 3 * ((1:ℝ)*lin d x + 0*lin c x)) := by
    funext x
    simp only [d, bin, lin_add, lin_smul, m0, m1, m2, n0, n1, n2]
    ring
  rw [he]
  exact ((binary_cube_times 1 0).comp d c).mono (by decide)

end TernaryQuartics
