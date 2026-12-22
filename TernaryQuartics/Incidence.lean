import TernaryQuartics.Hessian
import TernaryQuartics.Rotation

/-!
# From the rotating triangle to a real trisecant

Lemma 7.2 and Proposition 7.3. Express each Hessian in the basis formed by the other two
vertices and a transverse vector. The change of basis contributes a nonzero square in (7.2).
-/

noncomputable section
namespace TernaryQuartics.Polar
open Spectral
open scoped Matrix

def columns (p q n : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![p,q,n] j i

private def units : Fin 3 → V := ![![1,0,0], ![0,1,0], ![0,0,1]]

private theorem unit_coordinates (x : V) :
    x = x 0 • units 0 + x 1 • units 1 + x 2 • units 2 := by
  funext i
  fin_cases i
  all_goals simp [units]

private theorem hess_coeff (T : Polar) (e x v w : V) :
    (∑ i, (∑ j, w j * hessian T e x j i) * v i) = T.val e x v w := by
  change (∑ i, (∑ j, w j * T.val e x (units i) (units j)) * v i) = _
  refine Eq.trans ?_ (congrArg₂ (T.val e x) (unit_coordinates v).symm
    (unit_coordinates w).symm)
  simp only [Fin.sum_univ_three, T.add₃, T.add₄, T.smul₃, T.smul₄]
  ring

theorem gram_entry (T : Polar) (e x p q n : V) (i j : Fin 3) :
    ((columns p q n)ᵀ * hessian T e x * columns p q n) i j =
      T.val e x (![p,q,n] j) (![p,q,n] i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact hess_coeff T e x (![p,q,n] j) (![p,q,n] i)

def edge (T : Polar) (a b n : V) : Edge :=
  ⟨T.val a b b b, T.val a b b n, T.val a b n n⟩

/-- Swapping the endpoints of an edge negates its off-diagonal entry. -/
private theorem edge_reverse (T : Polar) (a b c n : V) (hs : a+b+c = 0)
    (hz : ∀ w, T.val a b c w = 0) :
    T.edge b a n = (T.edge a b n).reverse := by
  have ha : a = (-1 : ℝ) • b + (-1 : ℝ) • c := by
    rw [neg_one_smul, neg_one_smul]
    rw [add_assoc] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    abel
  have ha' (w : V) : T.val a b a w = -T.val a b b w := by
    calc
      _ = T.val a b ((-1 : ℝ) • b + (-1 : ℝ) • c) w := by
        exact congrArg (fun y => T.val a b y w) ha
      _ = _ := by rw [T.add₃, T.smul₃, T.smul₃, hz, mul_zero, add_zero, neg_one_mul]
  change Edge.mk (T.val b a a a) (T.val b a a n) (T.val b a n n) =
    Edge.mk (T.val a b b b) (-T.val a b b n) (T.val a b n n)
  rw [T.swap₁ b a a a, T.swap₁ b a a n, T.swap₁ b a n n, ha' a, ha' n,
    T.swap₃ a b b a, ha' b, neg_neg]

set_option maxHeartbeats 800000 in
private theorem gram_pencil (T : Polar) (a b c n : V)
    (hz : ∀ w, T.val a b c w = 0) (s t : ℝ) :
    (columns b c n)ᵀ * hessian T a (s • b + t • c) * columns b c n =
      pencilMatrix (T.edge a b n) (T.edge a c n) s t := by
  have hz' (w : V) : T.val a c b w = 0 := by rw [T.swap₂, hz]
  have hz₁ (w : V) : T.val a b w c = 0 := by rw [T.swap₃, hz]
  have hz₂ (w : V) : T.val a c w b = 0 := by rw [T.swap₃, hz']
  apply Matrix.ext
  intro i j
  rw [gram_entry]
  fin_cases i
  all_goals fin_cases j
  all_goals
    simp [edge, pencilMatrix, T.add₂, T.smul₂, hz, hz', hz₁, hz₂,
      T.swap₃ a b n b, T.swap₃ a c n c]

theorem pencil_hessian (T : Polar) (a b c n : V)
    (hz : ∀ w, T.val a b c w = 0) (s t : ℝ) :
    pencilCubic (T.edge a b n) (T.edge a c n) s t =
      (columns b c n).det ^ 2 * (hessian T a (s • b + t • c)).det := by
  rw [pencilCubic, ← gram_pencil T a b c n hz, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

private theorem permute_incidence {T : Polar} {a b c : V} (h : ∀ w, T.val a b c w = 0) :
    ∀ w, T.val b c a w = 0 := by
  intro w
  rw [T.swap₂, T.swap₁, h]

private theorem permute_sum {a b c : V} (h : a+b+c = 0) : b+c+a = 0 := by
  rw [add_comm, ← add_assoc, h]

private theorem distinct_reparam {s t u v : ℝ} (h : s*v - t*u ≠ 0) :
    -t*(u-v) - (s-t)*(-v) ≠ 0 := by
  rw [show -t*(u-v) - (s-t)*(-v) = s*v-t*u by ring]
  exact h

/-- Proof of Proposition 7.3. The substitution (s,t) ↦ (−t,s−t) puts the polar direction
first. -/
private theorem change_chart {T : Polar} {a b c n : V}
    (hs : a+b+c = 0) (hz : ∀ w, T.val a b c w = 0)
    (roots : ThreeRoots (pencilCubic (T.edge a b n) (T.edge a c n))) :
    ThreeRoots (fun s t => (hessian T a (s • a + t • b)).det) := by
  have change_line (s t : ℝ) : -t • a + (s-t) • b = s • b + t • c := by
    have hc : c = -(a+b) := eq_neg_of_add_eq_zero_right hs
    rw [hc, smul_neg, smul_add, neg_smul, sub_smul]
    abel
  obtain ⟨⟨s,t,hst⟩, x,y,u,v,w,z,h₁,h₂,h₃,h₄,h₅,h₆⟩ := roots
  rw [pencil_hessian T a b c n hz] at hst
  have hk := left_ne_zero_of_mul hst
  have root (i j : ℝ) (hij : pencilCubic (T.edge a b n) (T.edge a c n) i j = 0) :
      (hessian T a (-j • a + (i-j) • b)).det = 0 := by
    rw [change_line]
    rw [pencil_hessian T a b c n hz] at hij
    exact (mul_eq_zero.mp hij).resolve_left hk
  refine ⟨⟨-t, s-t, ?_⟩, -y, x-y, -v, u-v, -z, w-z,
    root _ _ h₁, root _ _ h₂, root _ _ h₃,
    distinct_reparam h₄, distinct_reparam h₅, distinct_reparam h₆⟩
  change (hessian T a (-t • a + (s-t) • b)).det ≠ 0
  rw [change_line]
  exact right_ne_zero_of_mul hst

private theorem pencil_nonempty (T : Polar) (a b c n : V)
    (hs : a+b+c = 0) (hz : ∀ w, T.val a b c w = 0)
    (hf : (columns b c n).det ≠ 0) (ha : (hessian T a a).det ≠ 0) :
    ∃ s t, pencilCubic (T.edge a b n) (T.edge a c n) s t ≠ 0 := by
  have he : (-1 : ℝ) • b + (-1 : ℝ) • c = a := by
    rw [neg_one_smul, neg_one_smul]
    rw [add_assoc] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    abel
  refine ⟨-1,-1, ?_⟩
  rw [pencil_hessian T a b c n hz, he]
  exact mul_ne_zero (pow_ne_zero _ hf) ha

/-- Apply Lemma 7.2 and change coordinates as in Proposition 7.3 to obtain a regular pair. -/
theorem trisecant_of_incidence (T : Polar) (a b c n : V)
    (hs : a+b+c = 0) (hz : ∀ w, T.val a b c w = 0)
    (hab : T.cubic a b ≠ 0) (hbc : T.cubic b c ≠ 0) (hca : T.cubic c a ≠ 0)
    (da : (columns b c n).det ≠ 0) (db : (columns c a n).det ≠ 0)
    (dc : (columns a b n).det ≠ 0)
    (ha : (hessian T a a).det ≠ 0) (hb : (hessian T b b).det ≠ 0)
    (hc : (hessian T c c).det ≠ 0) :
    ∃ e k, (hessian T e e).det ≠ 0 ∧
      ThreeRoots (fun s t => (hessian T e (s • e + t • k)).det) := by
  have hs' := permute_sum hs
  have hs'' := permute_sum hs'
  have hz' := permute_incidence hz
  have hz'' := permute_incidence hz'
  have pa := pencil_nonempty T a b c n hs hz da ha
  have pb := pencil_nonempty T b c a n hs' hz' db hb
  have pc := pencil_nonempty T c a b n hs'' hz'' dc hc
  have swap (p q : Edge) (hn : ∃ s t, pencilCubic p q s t ≠ 0) :
      ∃ s t, pencilCubic q p s t ≠ 0 := by
    obtain ⟨s,t,h⟩ := hn
    refine ⟨t,s,?_⟩
    rw [pencil_factor, mul_comm t s, add_comm (t * _), ← pencil_factor]
    exact h
  have pa' := swap _ _ pa
  have pb' := swap _ _ pb
  have pc' := swap _ _ pc
  rw [edge_reverse T a b c n hs hz] at pb'
  rw [edge_reverse T b c a n hs' hz'] at pc'
  rw [edge_reverse T c a b n hs'' hz''] at pa'
  have h := three_collinear (T.edge a b n) (T.edge b c n) (T.edge c a n)
    hab hbc hca pb' pc' pa'
  rw [← edge_reverse T a b c n hs hz, ← edge_reverse T b c a n hs' hz',
    ← edge_reverse T c a b n hs'' hz''] at h
  have hzb (w : V) : T.val b a c w = 0 := by rw [T.swap₁, hz]
  have hzc (w : V) : T.val c b a w = 0 := by rw [T.swap₁, hz']
  have hza (w : V) : T.val a c b w = 0 := by rw [T.swap₁, hz'']
  unfold OddThree at h
  rcases h with ⟨h₁,_,_⟩ | ⟨_,h₂,_⟩ | ⟨_,_,h₃⟩ | ⟨h₁,_,_⟩
  · exact ⟨b, a, hb, change_chart (by rw [add_comm b a, hs]) hzb h₁⟩
  · exact ⟨c, b, hc, change_chart (by rw [add_comm c b, hs']) hzc h₂⟩
  · exact ⟨a, c, ha, change_chart (by rw [add_comm a c, hs'']) hza h₃⟩
  · exact ⟨b, a, hb, change_chart (by rw [add_comm b a, hs]) hzb h₁⟩

theorem span_of_frame {p q n : V} (hf : (columns p q n).det ≠ 0)
    (X : V) : ∃ a b c : ℝ, X = a • p + b • q + c • n := by
  let y := (columns p q n)⁻¹ *ᵥ X
  have he : columns p q n *ᵥ y = X := by
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hf.isUnit, Matrix.one_mulVec]
  refine ⟨y 0, y 1, y 2, ?_⟩
  rw [← he]
  funext i
  simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

set_option maxHeartbeats 600000 in
private theorem columns_of_triangle {p q n : V} {u v : Plane} {d : ℝ}
    (hf : (columns p q n).det ≠ 0) (hd : 0 < d)
    (hu : pair u u = 4*d) (hv : pair v v = 4*d) (hm : pair u v = -2*d) :
    (columns (planePoint p q u) (planePoint p q v) n).det ≠ 0 := by
  have he : (columns (planePoint p q u) (planePoint p q v) n).det =
      (u.1*v.2-u.2*v.1) * (columns p q n).det := by
    simp [columns, planePoint, Matrix.det_fin_three]
    ring
  have area : (u.1*v.2-u.2*v.1)^2 = pair u u * pair v v - (pair u v)^2 := by
    unfold pair
    ring
  rw [hu, hv, hm] at area
  rw [he]
  refine mul_ne_zero ?_ hf
  intro hz
  rw [hz] at area
  nlinarith only [area, sq_pos_of_pos hd]

private theorem nonzero_form {T : Polar} {p q : V} {d : ℝ} {u : Plane}
    (hs : T.SquareSection p q) (hd : 0 < d) (hu : pair u u = 4*d) :
    T.form (planePoint p q u) ≠ 0 := by
  have he := hs u u u u
  intro hz
  unfold form at hz
  rw [hz, hu] at he
  nlinarith only [he, sq_pos_of_pos hd]

private theorem sum_points (p q : V) {u v w : Plane} (h : u+v+w = 0) :
    planePoint p q u + planePoint p q v + planePoint p q w = 0 := by
  have h₁ : u.1 + v.1 + w.1 = 0 := congrArg Prod.fst h
  have h₂ : u.2 + v.2 + w.2 = 0 := congrArg Prod.snd h
  calc
    _ = (u.1+v.1+w.1) • p + (u.2+v.2+w.2) • q := by
      unfold planePoint
      simp only [add_smul]
      abel
    _ = 0 := by rw [h₁, h₂, zero_smul, zero_smul, zero_add]

/-- Proposition 7.3. The normalized square and regularity off the quartic suffice. -/
theorem trisecant_of_square_section (T : Polar) (p q n : V)
    (hf : (columns p q n).det ≠ 0) (hs : T.SquareSection p q)
    (hreg : ∀ e, T.form e ≠ 0 → (hessian T e e).det ≠ 0) :
    ∃ e k, (hessian T e e).det ≠ 0 ∧
      ThreeRoots (fun s t => (hessian T e (s • e + t • k)).det) := by
  obtain ⟨u, v, w, d, h, hz, huv, hvw, hwu⟩ :=
    T.rotated_triangle p q n hs (span_of_frame hf)
  exact T.trisecant_of_incidence _ _ _ n (sum_points p q h.sum) hz huv hvw hwu
    (columns_of_triangle hf h.pos h.vv h.ww h.vw)
    (columns_of_triangle hf h.pos h.ww h.uu h.wu)
    (columns_of_triangle hf h.pos h.uu h.vv h.uv)
    (hreg _ (nonzero_form hs h.pos h.uu))
    (hreg _ (nonzero_form hs h.pos h.vv))
    (hreg _ (nonzero_form hs h.pos h.ww))

end TernaryQuartics.Polar
