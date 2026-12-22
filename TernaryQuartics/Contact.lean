import TernaryQuartics.Pencils

/-!
# A line through a kernel direction

Lemma 5.7 and Proposition 5.8. The algebraic contradiction uses the contact identity first at
p and then at u. The final argument excludes even the identically zero line section.
-/

noncomputable section
namespace TernaryQuartics.Polar

/-- A plane with a transverse direction chosen for the computations. -/
structure Frame (p u n : V) : Prop where
  first : p ≠ 0
  second : u ≠ 0
  independent : ∀ t : ℝ, t • p ≠ u
  opposite : ∀ t : ℝ, t • u ≠ p
  expand : ∀ y : V, ∃ a b c : ℝ, y = a • p + b • u + c • n

/-- The conclusion of Lemma 5.4 for every p and every vector in the kernel of Qₚ. -/
def SemidefiniteKernels (T : Polar) : Prop :=
  ∀ x : V, ∀ y ∈ T.polarKernel x, Semi (T.B x y)

/-- Lemma 5.7. The functional e ↦ ⟨eu³⟩ vanishes on K ∩ span(p,u). -/
def ContactIdentity (T : Polar) (p u : V) : Prop :=
  ∀ a b : ℝ, (∀ w, T.val p u (a • p + b • u) w = 0) →
    T.val (a • p + b • u) u u u = 0

/-- The last assertion of Lemma 5.7. Test first at p and then at u. -/
theorem contact_twice {T : Polar} {p u : V} (hs : SemidefiniteKernels T)
    (hpu : u ∈ T.polarKernel p) (hid : T.ContactIdentity p u) :
    p ∈ T.polarKernel u ∧ T.form u = 0 := by
  have hz (w : V) : T.val p u p w = 0 := by
    rw [T.swap₂]
    exact hpu w
  have hu : T.val p u u u = 0 := by
    simpa using hid 1 0 (by simpa using hz)
  have huv := isotropic (hs p u hpu) hu
  constructor
  · intro w
    rw [T.swap₂, T.swap₁]
    exact huv w
  · simpa [form] using hid 0 1 (by simpa using huv)

/-- Qₓ vanishes on span(p,u). With x = p this is case (i) of Definition 6.1. -/
def TotallyIsotropic (T : Polar) (x p u : V) : Prop :=
  T.val x x p p = 0 ∧ T.val x x p u = 0 ∧ T.val x x u u = 0

private theorem kernel_from_coordinates {T : Polar} {p u n x v : V}
    (fr : Frame p u n) (hp : T.val x x v p = 0) (hu : T.val x x v u = 0)
    (hn : T.val x x v n = 0) : v ∈ T.polarKernel x := by
  intro w
  obtain ⟨a, b, c, rfl⟩ := fr.expand w
  simp only [T.add₄, T.smul₄, hp, hu, hn, mul_zero, zero_add]

/-- The one-dimensional annihilator of the plane gives a kernel vector.
When the first transverse coefficient is nonzero, normalize the coefficient
of u to one. -/
private theorem kernel_combination {T : Polar} {p u n x : V}
    (fr : Frame p u n) (h : T.TotallyIsotropic x p u)
    (ha : T.val x x p n ≠ 0) :
    ∃ t : ℝ, u + t • p ∈ T.polarKernel x := by
  refine ⟨-T.val x x u n / T.val x x p n, kernel_from_coordinates fr ?_ ?_ ?_⟩
  · rw [T.add₃, T.smul₃, T.swap₃ x x u p, h.1, h.2.1]
    ring
  · rw [T.add₃, T.smul₃, h.2.1, h.2.2]
    ring
  · rw [T.add₃, T.smul₃, div_mul_cancel₀ _ ha, add_neg_cancel]

private theorem transverse_ne_zero {T : Polar} {p u n : V}
    (fr : Frame p u n) (h : T.TotallyIsotropic p p u) (hpu : u ∈ T.polarKernel p)
    (hd : Module.finrank ℝ (T.polarKernel p) ≤ 1) : T.val p p p n ≠ 0 := by
  intro ha
  have hp : p ∈ T.polarKernel p := kernel_from_coordinates fr h.1 h.2.1 ha
  have hle : Submodule.span ℝ ({u} : Set V) ≤ T.polarKernel p :=
    Submodule.span_le.mpr (by
      intro x hx
      have hxu : x = u := Set.mem_singleton_iff.mp hx
      rw [hxu]
      exact hpu)
  have he := Submodule.eq_of_le_of_finrank_le hle
    (by
      rw [finrank_span_singleton fr.second]
      exact hd)
  rw [← he] at hp
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hp
  exact fr.opposite t ht

/-- Proposition 5.8. The reverse contact identity is needed only after Qᵤp = 0. -/
theorem contact_contradiction {T : Polar} {p u n : V}
    (fr : Frame p u n) (hs : T.SemidefiniteKernels)
    (hpu : u ∈ T.polarKernel p)
    (hp : ∀ v, T.B p v = 0 → ∃ c : ℝ, c • p = v)
    (hu : ∀ v, T.B u v = 0 → ∃ c : ℝ, c • u = v)
    (hid : T.ContactIdentity p u)
    (hrev : p ∈ T.polarKernel u → T.ContactIdentity u p) : False := by
  obtain ⟨hup, hfu⟩ := contact_twice hs hpu hid
  have hfp := (contact_twice hs hup (hrev hup)).2
  have h₁ (w : V) : T.val p p u w = 0 := hpu w
  have h₂ (w : V) : T.val u u p w = 0 := hup w
  have h₃ (w : V) : T.val p u p w = 0 := by rw [T.swap₂, h₁]
  have h₄ (w : V) : T.val u p u w = 0 := by rw [T.swap₂, h₂]
  have h₅ (w : V) : T.val p u u w = 0 := by rw [T.swap₁, h₄]
  have h₆ (w : V) : T.val u p p w = 0 := by rw [T.swap₁, h₃]
  have h₇ : T.val p p p u = 0 := by rw [T.swap₃, h₁]
  have h₈ : T.val u u u p = 0 := by rw [T.swap₃, h₂]
  unfold form at hfp hfu
  have hs' : Frame u p n := by
    refine ⟨fr.second, fr.first, fr.opposite, fr.independent, ?_⟩
    intro w
    obtain ⟨a, b, c, h⟩ := fr.expand w
    exact ⟨b, a, c, by rw [add_comm (b • u) (a • p), ← h]⟩
  have ha := transverse_ne_zero fr ⟨hfp, h₇, h₁ u⟩ hpu
    (T.kernel_dimension p fr.first (hs p) hp).2
  have hd := transverse_ne_zero hs' ⟨hfu, h₈, h₂ p⟩ hup
    (T.kernel_dimension u fr.second (hs u) hu).2
  have hx : T.TotallyIsotropic (p+u) p u := by
    simp only [TotallyIsotropic, T.add₁, T.add₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hfp, hfu,
      zero_add, and_self]
  have hax : T.val (p+u) (p+u) p n ≠ 0 := by
    simpa only [T.add₁, T.add₂, h₂, h₃, h₆, add_zero, zero_add] using ha
  obtain ⟨t, ht⟩ := kernel_combination fr hx hax
  have hzero : T.val (p+u) (u+t • p) u u = 0 := by
    simp only [T.add₁, T.add₂, T.smul₂, h₁, h₄, h₅, hfu, mul_zero, zero_add]
  have hfinal := isotropic (hs _ _ ht) hzero n
  apply hd
  simpa only [T.add₁, T.add₂, T.smul₂, h₁, h₄, h₅, mul_zero, zero_add, add_zero] using hfinal

/-- Final assertion of Proposition 5.8. The three coefficient equalities include the zero
section. -/
theorem exclude_triple_section {T : Polar} {p u n : V}
    (fr : Frame p u n) (hs : T.SemidefiniteKernels)
    (hr : ∀ v ∈ T.polarKernel p, ∃ c : ℝ, c • p = v)
    (h : T.TotallyIsotropic p p u) : False := by
  by_cases ha : T.val p p p n = 0
  · have hp : p ∈ T.polarKernel p := kernel_from_coordinates fr h.1 h.2.1 ha
    have hu : u ∈ T.polarKernel p := isotropic (hs _ _ hp) h.2.2
    obtain ⟨c, hc⟩ := hr u hu
    exact fr.independent c hc
  · obtain ⟨t, ht⟩ := kernel_combination fr h ha
    obtain ⟨c, hc⟩ := hr _ ht
    apply fr.independent (c-t)
    rw [sub_smul, hc, add_sub_cancel_right]

end TernaryQuartics.Polar
