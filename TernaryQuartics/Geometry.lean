import TernaryQuartics.Basic

/-!
# Sign changes and collinear points on polar Hessians

Definition 1.5, Lemma 5.3 and Lemma 7.2. Nonzero pairwise determinants distinguish projective
representatives. The factorization in (7.2) reduces the three pencils to three edge minors.
-/

noncomputable section

namespace TernaryQuartics

/-- The nonzero condition and the three distinct projective roots in Definition 1.5. -/
def ThreeRoots (g : ℝ → ℝ → ℝ) : Prop :=
  (∃ s t, g s t ≠ 0) ∧
  ∃ x y u v w z, g x y = 0 ∧ g u v = 0 ∧ g w z = 0 ∧
    x*v - y*u ≠ 0 ∧ x*z - y*w ≠ 0 ∧ u*z - v*w ≠ 0

private theorem root_between {g : ℝ → ℝ} (hc : Continuous g)
    {a b : ℝ} (hab : a < b) (ha : g a < 0) (hb : 0 < g b) :
    ∃ t, a < t ∧ t < b ∧ g t = 0 := by
  obtain ⟨t, ⟨hat, htb⟩, h⟩ :=
    intermediate_value_Icc hab.le hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g a) (g b) from ⟨ha.le, hb.le⟩)
  refine ⟨t, lt_of_le_of_ne hat ?_, lt_of_le_of_ne htb ?_, h⟩
  · intro heq
    rw [heq, h] at ha
    exact lt_irrefl _ ha
  · intro heq
    rw [← heq, h] at hb
    exact lt_irrefl _ hb

/-- Lemma 5.3. Four alternating signs in the chart [s : 1] give three distinct roots. -/
theorem threeRoots_of_alternating {G : ℝ → ℝ → ℝ}
    (hc : Continuous (fun s => G s 1))
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : G a 1 < 0) (hb : 0 < G b 1) (hc' : G c 1 < 0) (hd : 0 < G d 1) :
    ThreeRoots G := by
  obtain ⟨x, _, hxb, hx⟩ := root_between hc hab ha hb
  obtain ⟨y, hby, hyc, hy⟩ := root_between hc.neg hbc (neg_lt_zero.mpr hb) (neg_pos.mpr hc')
  obtain ⟨z, hcz, _, hz⟩ := root_between hc hcd hc' hd
  have hxy := hxb.trans hby
  have hyz := hyc.trans hcz
  refine ⟨⟨a, 1, ha.ne⟩, x, 1, y, 1, z, 1, hx, ?_, hz, ?_, ?_, ?_⟩
  · exact neg_eq_zero.mp hy
  · simpa using sub_ne_zero.mpr hxy.ne
  · simpa using sub_ne_zero.mpr (hxy.trans hyz).ne
  · simpa using sub_ne_zero.mpr hyz.ne

/-- The regular case of (5.2) after orienting the leading term positively. -/
theorem sign_along_line {G : ℝ → ℝ → ℝ} (hc : Continuous (fun s => G s 1))
    (left : ∃ s, s < 0 ∧ G s 1 < 0) (right : ∃ t, 1 < t ∧ 0 < G t 1)
    (hno : ¬ ThreeRoots G) (h₀ : 0 < G 0 1) : 0 ≤ G 1 1 := by
  obtain ⟨s, hs, hgs⟩ := left
  obtain ⟨t, ht, hgt⟩ := right
  by_contra! h₁
  exact hno (threeRoots_of_alternating hc hs zero_lt_one ht hgs h₀ h₁ hgt)

/-- Of three distinct projective points at least one avoids both axes. -/
private theorem off_axes {g : ℝ → ℝ → ℝ} (h : ThreeRoots g) :
    ∃ x y, g x y = 0 ∧ x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨_, x, y, u, v, w, z, hg, hf, he, h₁, h₂, h₃⟩ := h
  by_contra bad
  have axis : ∀ a b, g a b = 0 → a = 0 ∨ b = 0 := by
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    by_contra hb
    exact bad ⟨a, b, h, ha, hb⟩
  rcases axis x y hg with ha | ha
  all_goals rcases axis u v hf with hb | hb
  all_goals rcases axis w z he with hc | hc
  all_goals simp [ha, hb, hc] at h₁ h₂ h₃

/-- Lemma 7.2. The residual linear factor must be nonzero at both coordinate roots. -/
theorem threeRoots_factored {g : ℝ → ℝ → ℝ} {A B : ℝ}
    (hg : ∀ s t, g s t = s*t*(s*A + t*B)) (hn : ∃ s t, g s t ≠ 0) :
    ThreeRoots g ↔ A ≠ 0 ∧ B ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s, t, he, hs, ht⟩ := off_axes h
    rw [hg] at he
    have hc := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hs ht)
    obtain ⟨u, v, huv⟩ := hn
    have bad : A = 0 → B = 0 → False := by
      intro ha hb
      exact huv (by simp [hg, ha, hb])
    constructor
    · intro ha
      rw [ha, mul_zero, zero_add] at hc
      exact bad ha ((mul_eq_zero.mp hc).resolve_left ht)
    · intro hb
      rw [hb, mul_zero, add_zero] at hc
      exact bad ((mul_eq_zero.mp hc).resolve_left hs) hb
  · rintro ⟨ha, hb⟩
    refine ⟨hn, 1, 0, 0, 1, B, -A, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hg]
    · simp [hg]
    · rw [hg]
      ring
    · norm_num
    · simpa using ha
    · simpa using hb

/-- The restriction of B(eᵢ,eⱼ) to the basis eⱼ,n, where n is transverse
to the line. The third vector eₖ lies in its kernel. -/
structure Edge where
  a : ℝ
  b : ℝ
  c : ℝ

def Edge.minor (p : Edge) : ℝ := p.a * p.c - p.b^2

/-- The three representatives can be scaled to have sum zero.
Changing the reference vertex then negates the mixed entry. -/
def Edge.reverse (p : Edge) : Edge := ⟨p.a, -p.b, p.c⟩

theorem Edge.reverse_minor (p : Edge) : p.reverse.minor = p.minor := by
  simp [Edge.reverse, Edge.minor]

/-- The matrix preceding (7.2). Incidence gives the two off-diagonal zeros. -/
def pencilMatrix (p q : Edge) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![s*p.a, 0, s*p.b], ![0, t*q.a, t*q.b],
    ![s*p.b, t*q.b, s*p.c + t*q.c]]

def pencilCubic (p q : Edge) (s t : ℝ) : ℝ := (pencilMatrix p q s t).det

/-- The determinant factorization in (7.2), in the adapted basis. -/
theorem pencil_factor (p q : Edge) (s t : ℝ) :
    pencilCubic p q s t = s*t*(s*(q.a*p.minor) + t*(p.a*q.minor)) := by
  rw [pencilCubic, Matrix.det_fin_three]
  simp [pencilMatrix, Edge.minor]
  ring

theorem pencil_three_iff {p q : Edge} (hp : p.a ≠ 0) (hq : q.a ≠ 0)
    (hn : ∃ s t, pencilCubic p q s t ≠ 0) :
    ThreeRoots (pencilCubic p q) ↔ p.minor ≠ 0 ∧ q.minor ≠ 0 := by
  rw [threeRoots_factored (pencil_factor p q) hn]
  simp [hp, hq]

private theorem nonzero_minor {p q : Edge} (hn : ∃ s t, pencilCubic p q s t ≠ 0) :
    p.minor ≠ 0 ∨ q.minor ≠ 0 := by
  obtain ⟨s, t, h⟩ := hn
  by_contra! hzero
  exact h (by simp [pencil_factor, hzero.1, hzero.2])

/-- Exactly one or all three of the listed propositions hold. -/
def OddThree (P Q R : Prop) : Prop :=
  (P ∧ ¬ Q ∧ ¬ R) ∨ (¬ P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R) ∨ (P ∧ Q ∧ R)

private theorem parity_core {P Q R : Prop} (hpq : P ∨ Q) (hqr : Q ∨ R) (hrp : R ∨ P) :
    OddThree (P ∧ Q) (Q ∧ R) (R ∧ P) := by
  by_cases hp : P
  · by_cases hq : Q
    · by_cases hr : R
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hp,hq⟩, ⟨hq,hr⟩, ⟨hr,hp⟩⟩))
      · exact Or.inl ⟨⟨hp,hq⟩, fun h => hr h.2, fun h => hr h.1⟩
    · have hr := hqr.resolve_left hq
      exact Or.inr (Or.inr (Or.inl ⟨fun h => hq h.2, fun h => hq h.1, ⟨hr,hp⟩⟩))
  · have hq := hpq.resolve_left hp
    have hr := hrp.resolve_right hp
    exact Or.inr (Or.inl ⟨fun h => hp h.1, ⟨hq,hr⟩, fun h => hp h.2⟩)

/-- The parity assertion in Lemma 7.2 for edges 12, 23, 31. Nonzero pencils rule out two
vanishing edge minors. -/
theorem three_collinear (p q r : Edge)
    (hp : p.a ≠ 0) (hq : q.a ≠ 0) (hr : r.a ≠ 0)
    (hpq : ∃ s t, pencilCubic p.reverse q s t ≠ 0)
    (hqr : ∃ s t, pencilCubic q.reverse r s t ≠ 0)
    (hrp : ∃ s t, pencilCubic r.reverse p s t ≠ 0) :
    OddThree (ThreeRoots (pencilCubic p.reverse q))
      (ThreeRoots (pencilCubic q.reverse r)) (ThreeRoots (pencilCubic r.reverse p)) := by
  have h₁ := nonzero_minor hpq
  have h₂ := nonzero_minor hqr
  have h₃ := nonzero_minor hrp
  rw [pencil_three_iff (p := p.reverse) hp hq hpq,
    pencil_three_iff (p := q.reverse) hq hr hqr,
    pencil_three_iff (p := r.reverse) hr hp hrp]
  simp only [Edge.reverse_minor] at h₁ h₂ h₃ ⊢
  exact parity_core h₁ h₂ h₃

end TernaryQuartics
