import TernaryQuartics.Kernel
import TernaryQuartics.Polar

/-!
# Dimension of a semidefinite pencil

Lemma 5.1. The trace is injective on the space of semidefinite mixed polars arising from the
kernel. Either weak sign is allowed.
-/

noncomputable section
namespace TernaryQuartics.Polar

/-- The map u ↦ B(p,u). -/
def mixedMap (T : Polar) (p : V) : V →ₗ[ℝ] (V → V → ℝ) where
  toFun := T.B p
  map_add' u v := by
    funext x y
    exact T.add₂ p u v x y
  map_smul' a u := by
    funext x y
    exact T.smul₂ a p u x y

/-- Kernel of the quadratic polar Qₚ. -/
def polarKernel (T : Polar) (p : V) : Submodule ℝ V where
  carrier := {u | ∀ w, T.val p p u w = 0}
  zero_mem' := by
    intro w
    simpa using T.smul₃ 0 p p p w
  add_mem' := by
    intro u v hu hv w
    rw [T.add₃, hu w, hv w, zero_add]
  smul_mem' := by
    intro a u hu w
    rw [T.smul₃, hu w, mul_zero]

/-- A semidefinite mixed polar may have either sign. -/
def Semi (A : V → V → ℝ) : Prop :=
  (∀ x, 0 ≤ A x x) ∨ (∀ x, A x x ≤ 0)

/-- The observation preceding Lemma 5.1. A null vector of a semidefinite form lies in its
kernel. -/
theorem isotropic {T : Polar} {p u v : V} (hs : Semi (T.B p u))
    (hv : T.val p u v v = 0) (w : V) : T.val p u v w = 0 := by
  have expand (t : ℝ) : T.B p u (w + t • v) (w + t • v) =
      T.val p u w w + 2*t*T.val p u v w := by
    simp only [B, T.add₃, T.add₄, T.smul₃, T.smul₄, hv, T.swap₃ p u w v]
    ring
  apply isotropic_mixed_zero (T.val p u w w)
  rcases hs with hp | hn
  · left
    intro t
    rw [← expand]
    exact hp _
  · right
    intro t
    rw [← expand]
    exact hn _

private def i₀ : V := ![1,0,0]
private def i₁ : V := ![0,1,0]
private def i₂ : V := ![0,0,1]

private theorem coordinates (x : V) :
    x = x 0 • i₀ + x 1 • i₁ + x 2 • i₂ := by
  funext i
  fin_cases i
  all_goals simp [i₀, i₁, i₂]

def traceForm : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun A := A i₀ i₀ + A i₁ i₁ + A i₂ i₂
  map_add' A B := by
    simp only [Pi.add_apply]
    ring
  map_smul' a A := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem zero_of_trace_zero {T : Polar} {p u : V} (hs : Semi (T.B p u))
    (hz : traceForm (T.B p u) = 0) : T.B p u = 0 := by
  change T.B p u i₀ i₀ + T.B p u i₁ i₁ + T.B p u i₂ i₂ = 0 at hz
  have hd : T.B p u i₀ i₀ = 0 ∧ T.B p u i₁ i₁ = 0 ∧ T.B p u i₂ i₂ = 0 := by
    rcases hs with h | h
    all_goals
      refine ⟨?_, ?_, ?_⟩
      all_goals linarith only [hz, h i₀, h i₁, h i₂]
  funext x y
  change T.val p u x y = 0
  rw [coordinates x]
  simp only [T.add₃, T.smul₃, isotropic hs (v := i₀) hd.1 y,
    isotropic hs (v := i₁) hd.2.1 y, isotropic hs (v := i₂) hd.2.2 y,
    mul_zero, zero_add]

/-- First assertion of Lemma 5.1, applied to the image of the polar kernel. -/
theorem pencil_dimension (T : Polar) (p : V)
    (hs : ∀ u ∈ T.polarKernel p, Semi (T.B p u)) :
    Module.finrank ℝ ((T.polarKernel p).map (T.mixedMap p)) ≤ 1 := by
  let W := (T.polarKernel p).map (T.mixedMap p)
  have hinj : Function.Injective (traceForm.comp W.subtype) := by
    intro x y h
    change traceForm x.val = traceForm y.val at h
    have hm : x.val - y.val ∈ W := W.sub_mem x.property y.property
    obtain ⟨u, hu, he⟩ := hm
    change T.B p u = x.val - y.val at he
    have hz : traceForm (T.B p u) = 0 := by
      rw [he, map_sub, h, sub_self]
    apply Subtype.ext
    exact sub_eq_zero.mp (he.symm.trans (zero_of_trace_zero (hs u hu) hz))
  simpa [W] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Second assertion of Lemma 5.1. Injectivity of Lₚ and the nullity bound hold for p ≠ 0. -/
theorem kernel_dimension (T : Polar) (p : V) (hp : p ≠ 0)
    (hs : ∀ u ∈ T.polarKernel p, Semi (T.B p u))
    (hline : ∀ u, T.B p u = 0 → ∃ c : ℝ, c • p = u) :
    Function.Injective (T.mixedMap p) ∧ Module.finrank ℝ (T.polarKernel p) ≤ 1 := by
  let L := T.mixedMap p
  have hsmall := T.pencil_dimension p hs
  have hker : LinearMap.ker L ≤ Submodule.span ℝ ({p} : Set V) := by
    intro u hu
    exact Submodule.mem_span_singleton.mpr (hline u hu)
  have hLp : L p ≠ 0 := by
    intro h
    have htop : T.polarKernel p = ⊤ := by
      apply top_unique
      intro u _ w
      exact congrFun (congrFun h u) w
    rw [htop, Submodule.map_top] at hsmall
    have hd := Submodule.finrank_mono hker
    rw [finrank_span_singleton hp] at hd
    have hr := L.finrank_range_add_finrank_ker
    have hdV : Module.finrank ℝ V = 3 := by simp [V]
    rw [hdV] at hr
    change Module.finrank ℝ (LinearMap.range L) ≤ 1 at hsmall
    omega
  have inj : Function.Injective L := by
    intro u v h
    have he : T.B p (u-v) = 0 := (map_sub L u v).trans (sub_eq_zero.mpr h)
    obtain ⟨c, hc⟩ := hline (u-v) he
    have hz : c • L p = 0 := by
      rw [← map_smul, hc]
      exact he
    have hc0 := (smul_eq_zero.mp hz).resolve_right hLp
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  refine ⟨inj, ?_⟩
  let K := T.polarKernel p
  let f : K →ₗ[ℝ] K.map L :=
    (L.comp K.subtype).codRestrict (K.map L) (fun u => ⟨u.val, u.property, rfl⟩)
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply inj
    exact congrArg (fun w : K.map L => w.val) h
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans hsmall

end TernaryQuartics.Polar
