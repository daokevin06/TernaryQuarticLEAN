import TernaryQuartics.Geometry
import TernaryQuartics.Hessian
import TernaryQuartics.Kernel

/-!
# Orienting the Hessian along a direction

Lemma 5.3. At a regular direction orient the leading term positively, independently of the
parallel line. A path to one regular point extends the sign rule to singular directions.
-/

noncomputable section

open Filter
open scoped Topology
namespace TernaryQuartics.Spectral

private theorem opposite_ends (g : ℝ → ℝ → ℝ) (hc : Continuous (g 1))
    (hp : 0 < g 1 0)
    (scale : ∀ r : ℝ, r ≠ 0 → g 1 r = r^3 * g (1/r) 1) :
    (∃ a, a < 0 ∧ g a 1 < 0) ∧ (∃ b, 1 < b ∧ 0 < g b 1) := by
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < g 1 r :=
    Filter.Tendsto.eventually_const_lt hp hc.continuousAt
  constructor
  · have hleft : ∀ᶠ r in 𝓝[<] (0 : ℝ), r < 0 := self_mem_nhdsWithin
    obtain ⟨r, hr, hgr⟩ := (hleft.and (hpos.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨1/r, div_neg_of_pos_of_neg zero_lt_one hr, ?_⟩
    rw [scale r hr.ne] at hgr
    have hn : r^3 < 0 := by
      rw [show r^3 = r^2*r by ring]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr.ne) hr
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn.le h)) hgr
  · have hright : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 := eventually_lt_nhds zero_lt_one
    obtain ⟨r, hr, hlt, hgr⟩ :=
      (hright.and ((hsmall.and hpos).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨1/r, (lt_div_iff₀ hr).mpr (by simpa using hlt), ?_⟩
    rw [scale r hr.ne'] at hgr
    exact pos_of_mul_pos_right hgr (pow_nonneg hr.le 3)

private theorem remove_weight {g f : ℝ → ℝ → ℝ} {σ : ℝ} (hs : σ ≠ 0)
    (hg : ∀ s t, g s t = σ * f s t) (roots : ThreeRoots g) : ThreeRoots f := by
  obtain ⟨⟨s,t,hn⟩, x,y,u,v,w,z,h₁,h₂,h₃,hxy,hxz,hyz⟩ := roots
  rw [hg] at hn h₁ h₂ h₃
  refine ⟨⟨s,t,?_⟩, x,y,u,v,w,z,?_,?_,?_,hxy,hxz,hyz⟩
  · intro he
    exact hn (by rw [he, mul_zero])
  · exact (mul_eq_zero.mp h₁).resolve_left hs
  · exact (mul_eq_zero.mp h₂).resolve_left hs
  · exact (mul_eq_zero.mp h₃).resolve_left hs

/-- First part of Lemma 5.3. The sign is chosen using Gₑ(e), before X is specified. -/
theorem orientation_at_regular (T : Polar) (e : V)
    (hΔ : (hessian T e e).det ≠ 0)
    (hno : ∀ X : V, ¬ ThreeRoots (fun s t => (hessian T e (s • e + t • X)).det)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ X : V,
      0 < σ * (hessian T e X).det → 0 ≤ σ * (hessian T e (X+e)).det := by
  obtain ⟨σ, hσ, hp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (hessian T e e).det := by
    rcases lt_or_gt_of_ne hΔ with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hs : σ ≠ 0 := by
    intro h
    simp [h] at hp
  refine ⟨σ, hσ, ?_⟩
  intro X hX
  let A := hessian T e e
  let B := hessian T e X
  let g := fun s t : ℝ => σ * (s • A + t • B).det
  have hg (s t : ℝ) : g s t = σ * (hessian T e (s • e + t • X)).det := by
    rw [hessian_pencil]
  have hleft : Continuous (fun t : ℝ => (1 : ℝ) • A + t • B) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hright : Continuous (fun s : ℝ => s • A + (1 : ℝ) • B) :=
    (continuous_id.smul continuous_const).add continuous_const
  have h₁ : Continuous (g 1) := continuous_const.mul hleft.matrix_det
  have h₂ : Continuous (fun s => g s 1) := continuous_const.mul hright.matrix_det
  have hscale (r : ℝ) (hr : r ≠ 0) : g 1 r = r^3 * g (1/r) 1 := by
    have he : (1 : ℝ) • A + r • B = r • ((1/r) • A + (1 : ℝ) • B) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hr, one_smul ℝ B]
    dsimp [g]
    rw [he, Matrix.det_smul, Fintype.card_fin, mul_left_comm]
  obtain ⟨hl,hr⟩ := opposite_ends g h₁ (by simpa [hg] using hp) hscale
  have no : ¬ ThreeRoots g := fun roots => hno X (remove_weight hs hg roots)
  have hstart : 0 < g 0 1 := by simpa [hg] using hX
  have hend := sign_along_line (G := g) h₂ hl hr no hstart
  simpa only [hg, one_smul, add_comm e X] using hend

/-- An affine path from the prescribed point to a regular one. -/
def path (u v : V) (t : ℝ) : V := (1-t) • u + t • v

theorem path_start (u v : V) : path u v 0 = u := by simp [path]

theorem path_constant (u : V) (t : ℝ) : path u u t = u := by
  rw [path, ← add_smul, sub_add_cancel, one_smul]

theorem path_add (x u v : V) (t : ℝ) :
    path (x+u) (x+v) t = x + path u v t := by
  funext i
  simp only [path, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hessian_first (T : Polar) (u v x : V) (s t : ℝ) :
    hessian T (s • u + t • v) x = s • hessian T u x + t • hessian T v x := by
  apply Matrix.ext
  intro i j
  simp only [hessian, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    T.add₁, T.smul₁]

set_option maxHeartbeats 2000000 in
/-- All entries are quadratic in t, so the determinant is real analytic. -/
theorem det_path (T : Polar) (u v x y : V) :
    AnalyticOnNhd ℝ (fun t => (hessian T (path u v t) (path x y t)).det) Set.univ := by
  intro t _
  simp only [path, hessian_first, hessian_pencil, Matrix.det_fin_three,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private def sign_rule (T : Polar) (e : V) (σ : ℝ) : Prop :=
  ∀ X : V, 0 < σ * (hessian T e X).det → 0 ≤ σ * (hessian T e (X+e)).det

/-- A violation involves just two strict inequalities at a single point X. -/
private theorem failure_near (T : Polar) (e p : V) (σ : ℝ)
    (h : ¬ sign_rule T e σ) : ∀ᶠ t in 𝓝 (0 : ℝ), ¬ sign_rule T (path e p t) σ := by
  unfold sign_rule at h
  push_neg at h
  obtain ⟨X,hX,hY⟩ := h
  have left : ContinuousAt (fun t => σ * (hessian T (path e p t) (path X X t)).det) 0 :=
    continuousAt_const.mul ((det_path T e p X X) 0 (Set.mem_univ _)).continuousAt
  have right : ContinuousAt (fun t =>
      σ * (hessian T (path e p t) (path (X+e) (X+p) t)).det) 0 :=
    continuousAt_const.mul ((det_path T e p (X+e) (X+p)) 0 (Set.mem_univ _)).continuousAt
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < σ * (hessian T (path e p t) (path X X t)).det :=
    Filter.Tendsto.eventually_const_lt (by simpa only [path_start] using hX) left
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ),
      σ * (hessian T (path e p t) (path (X+e) (X+p) t)).det < 0 :=
    Filter.Tendsto.eventually_lt_const (by simpa only [path_start] using hY) right
  filter_upwards [hl,hr] with t ht ht'
  rw [path_constant] at ht
  rw [path_add] at ht'
  exact fun good => (not_lt_of_ge (good X ht)) ht'

/-- Lemma 5.3. A single regular point suffices to extend (5.2) to every e. -/
theorem orientation_from_regular (T : Polar) (p : V)
    (hreg : (hessian T p p).det ≠ 0)
    (hno : ∀ u X : V, (hessian T u u).det ≠ 0 →
      ¬ ThreeRoots (fun s t => (hessian T u (s • u + t • X)).det)) (e : V) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ X : V,
      0 < σ * (hessian T e X).det → 0 ≤ σ * (hessian T e (X+e)).det := by
  by_contra bad
  have f₁ := failure_near T e p 1 (fun h => bad ⟨1,Or.inl rfl,h⟩)
  have f₂ := failure_near T e p (-1) (fun h => bad ⟨-1,Or.inr rfl,h⟩)
  have hz : (fun t => (hessian T (path e p t) (path e p t)).det) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [f₁,f₂] with t ht ht'
    by_contra hn
    obtain ⟨σ,hσ,rule⟩ := orientation_at_regular T (path e p t) hn
      (fun X => hno _ X hn)
    rcases hσ with rfl | rfl
    · exact ht rule
    · exact ht' rule
  have hid := (det_path T e p e p).eq_of_eventuallyEq analyticOnNhd_const hz
  apply hreg
  simpa [path] using congrFun hid 1

end TernaryQuartics.Spectral

