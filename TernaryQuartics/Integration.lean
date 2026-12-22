import TernaryQuartics.Mixed
import TernaryQuartics.Shift

/-!
# Integrating a moving decomposition of a fixed polar

Lemma 4.5. The increment formula gives (4.2). Treat the two exceptional cases at zero before
choosing a nonzero parameter.
-/

noncomputable section
open Filter
open scoped Topology
namespace TernaryQuartics

theorem lin_translate (L u v : V) (s : ℝ) :
    lin L (u + s • v) = lin L u + s * lin L v := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

namespace Moving

/-- The sum Uₜ of the first three integrated powers in Lemma 4.5. -/
def part (d : Fin 3 → ℝ) (L : Fin 3 → V) (x : V) : ℝ :=
  ∑ i, d i * lin (L i) x ^ 4

def slice (e : V) (d : Fin 3 → ℝ) (L : Fin 3 → V) (x : V) : ℝ :=
  ∑ i, d i * lin (L i) e * lin (L i) x ^ 3

private theorem part_diff (d : Fin 3 → ℝ) (L : Fin 3 → V) (u e : V) (r : ℝ) :
    part d L (u + r • e) - part d L u =
    2*r/3 * (slice e d L u + 4 * slice e d L (u + (r/2) • e) +
      slice e d L (u + r • e)) := by
  unfold part slice
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [lin_translate]
  ring

/-- The normalized binary coefficients of Hₜ in Lemma 4.5. -/
def moments (T : Polar) (k n : V) (d : Fin 3 → ℝ) (L : Fin 3 → V) (i : Fin 5) : ℝ :=
  T.restrict k n i - ∑ j, d j * lin (L j) k ^ (4-i.val) * lin (L j) n ^ i.val

set_option maxHeartbeats 1800000 in
private theorem restriction (T : Polar) (k n : V) (d : Fin 3 → ℝ) (L : Fin 3 → V)
    (y z : ℝ) :
    T.form (y • k + z • n) - part d L (y • k + z • n) =
      bin (moments T k n d L) y z := by
  rw [T.restrict_eq]
  have h (j : Fin 3) :
      lin (L j) (y • k + z • n) = y * lin (L j) k + z * lin (L j) n := by
    simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp [part, h, moments, bin, Fin.sum_univ_three]
  ring

/-- Coordinates of the line before the motion. The coordinate x is dual to e.
The equations record precisely what the integration argument uses. -/
structure Frame where
  e : V
  k : V
  n : V
  x : V
  y : V
  z : V
  coords : ∀ u : V, u = (lin y u • k + lin z u • n) + lin x u • e
  xe : lin x e = 1
  ze : lin z e = 0
  xbase : ∀ r s : ℝ, lin x (r • k + s • n) = 0
  zbase : ∀ r s : ℝ, lin z (r • k + s • n) = s

def Frame.moved (f : Frame) (t : ℝ) : V := f.z + t • f.x

/-- The last coefficient need not be nonzero and t may be zero. -/
def Cubes (T : Polar) (f : Frame) (d : Fin 3 → ℝ) (L : Fin 3 → V) (b t : ℝ) : Prop :=
  ∀ u : V, T.cubic f.e u = slice f.e d L u + b * lin (f.moved t) u ^ 3

private def increment (b t x z : ℝ) : ℝ :=
  2*x / 3 * (b*z^3 + 4*b*(z + x/2*t)^3 + b*(z + x*t)^3)

private theorem expansion (T : Polar) (f : Frame) (d : Fin 3 → ℝ) (L : Fin 3 → V)
    (b t : ℝ) (hc : Cubes T f d L b t) (u : V) :
    T.form u = part d L u + bin (moments T f.k f.n d L) (lin f.y u) (lin f.z u)
      + increment b t (lin f.x u) (lin f.z u) := by
  let w := lin f.y u • f.k + lin f.z u • f.n
  have h := T.integrate w f.e (lin f.x u)
  have hp := part_diff d L w f.e (lin f.x u)
  have hw : lin (f.moved t) w = lin f.z u := by
    simp only [Frame.moved, lin_add, lin_smul, w, f.xbase, f.zbase, mul_zero, add_zero]
  have he : lin (f.moved t) f.e = t := by
    simp [Frame.moved, lin_add, lin_smul, f.xe, f.ze]
  have hu : w + lin f.x u • f.e = u := (f.coords u).symm
  unfold Cubes at hc
  rw [hc, hc, hc, lin_translate (f.moved t) w f.e (lin f.x u / 2),
    lin_translate (f.moved t) w f.e (lin f.x u), hw, he] at h
  rw [hu] at h hp
  rw [← restriction]
  unfold increment
  change T.form u = part d L u + (T.form w - part d L w) + _
  linear_combination h - hp

/-- The nonzero parameter case of (4.2), including the factor 1/t. -/
theorem integrate_nonzero (T : Polar) (f : Frame) (d : Fin 3 → ℝ) (L : Fin 3 → V)
    (b t : ℝ) (hc : Cubes T f d L b t) (ht : t ≠ 0) (u : V) :
    T.form u = (part d L u + (b/t) * lin (f.moved t) u ^ 4) +
      (bin (moments T f.k f.n d L) (lin f.y u) (lin f.z u) - (b/t) * lin f.z u ^ 4) := by
  rw [expansion T f d L b t hc, Frame.moved, lin_add, lin_smul]
  unfold increment
  field_simp
  ring

/-- The zero parameter case of (4.2) when b(0) vanishes or z³ divides H₀. -/
private theorem at_zero (T : Polar) (f : Frame) (d : Fin 3 → ℝ) (L : Fin 3 → V)
    (b : ℝ) (hc : Cubes T f d L b 0) (m : Fin 5 → ℝ) (hm : m = moments T f.k f.n d L)
    (hex : b = 0 ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0)) :
    HasLength T.form 7 := by
  have hp : HasLength (part d L) 3 := ⟨d,L,fun _ => rfl⟩
  have hf (u : V) := expansion T f d L b 0 hc u
  rcases hex with hb | ⟨h0,h1,h2⟩
  · have eq : T.form = fun u => part d L u + bin m (lin f.y u) (lin f.z u) := by
      funext u
      rw [hf, hm, hb]
      simp [increment]
    rw [eq]
    exact hp.add ((binary_four m).comp f.y f.z)
  · let w := ((4*b) • f.x + (4*m 3) • f.y) + m 4 • f.z
    have eq : T.form = fun u => part d L u +
        lin f.z u ^ 3 * (1 * lin w u + 0 * lin f.z u) := by
      funext u
      rw [hf, ← hm]
      simp only [w, bin, h0, h1, h2, increment, lin_add, lin_smul]
      ring
    rw [eq]
    exact hp.add ((binary_cube_times 1 0).comp w f.z)

set_option maxHeartbeats 1500000 in
/-- Lemma 4.5 for normalized weights dᵢ = cᵢ/Lᵢ(e). The coefficient b may vanish at zero. -/
theorem seven (T : Polar) (f : Frame) (d : ℝ → Fin 3 → ℝ)
    (L : ℝ → Fin 3 → V) (b : ℝ → ℝ)
    (hd : ContinuousAt d 0) (hL : ContinuousAt L 0) (hb : ContinuousAt b 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), Cubes T f (d t) (L t) (b t) t) :
    HasLength T.form 7 := by
  let m := fun t => moments T f.k f.n (d t) (L t)
  by_cases hex : b 0 = 0 ∨ (m 0 0 = 0 ∧ m 0 1 = 0 ∧ m 0 2 = 0)
  · exact at_zero T f (d 0) (L 0) (b 0) hc.self_of_nhds (m 0) rfl hex
  have hm : ContinuousAt m 0 := by
    have h : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → V) =>
        moments T f.k f.n p.1 p.2) := by
      unfold moments lin
      fun_prop
    exact h.continuousAt.comp (f := fun t => (d t, L t)) (hd.prodMk hL)
  obtain ⟨t, ht, hc', hbin⟩ := binary_moving m b
    (fun t => Cubes T f (d t) (L t) (b t) t) hm hb
    (fun h => hex (.inl h)) (fun h => hex (.inr h)) hc
  have h3 : HasLength (part (d t) (L t)) 3 := ⟨d t,L t,fun _ => rfl⟩
  have h4 := h3.add (single (b t / t) (f.moved t))
  have heq := funext (integrate_nonzero T f (d t) (L t) (b t) t hc' ht)
  rw [heq]
  exact h4.add (hbin.comp f.y f.z)

end Moving
end TernaryQuartics
