import TernaryQuartics.Contact
import TernaryQuartics.Incidence

/-!
# Extracting the linear identity from a sign condition

Lemma 5.7. Factor the determinant as in (5.5) and test the sign condition at p, p+u and p−u.
The last two cofactors average to the nonzero cofactor at p.
-/

noncomputable section
namespace TernaryQuartics.Polar
open Spectral
open scoped Matrix

def OneSign (f : ℝ → ℝ) : Prop := (∀ t, 0 ≤ f t) ∨ (∀ t, f t ≤ 0)

private theorem extremum_zero {f : ℝ → ℝ} {a b : ℝ} (hs : OneSign f)
    (h : ∀ t, f t = t*(a+t*b)) : a = 0 := by
  have hd : HasDerivAt f a 0 := by
    rw [funext h]
    have hg : DifferentiableAt ℝ (fun t : ℝ => a + t*b) 0 := by fun_prop
    simpa using (hasDerivAt_id' (0 : ℝ)).mul hg.hasDerivAt
  have h₀ : f 0 = 0 := by simp [h]
  rcases hs with hp | hn
  · have hm : IsLocalMin f 0 :=
      Filter.Eventually.of_forall (fun t => h₀.le.trans (hp t))
    exact hm.hasDerivAt_eq_zero hd
  · have hm : IsLocalMax f 0 :=
      Filter.Eventually.of_forall (fun t => (hn t).trans h₀.ge)
    exact hm.hasDerivAt_eq_zero hd

/-- The cofactor A(e) in (5.5). -/
def complementary (T : Polar) (p n e : V) : ℝ :=
  T.val e p p p * T.val e p n n - T.val e p p n ^ 2

set_option maxHeartbeats 1000000 in
private theorem cofactor_expansion (T : Polar) (p u n e : V)
    (hz : ∀ w, T.val e p u w = 0) (t : ℝ) :
    ((columns p u n)ᵀ * hessian T e (p+t • u) * columns p u n).det =
      t * (T.val e u u u * T.complementary p n e +
        t * (T.val e p p p * (T.val e u u u*T.val e u n n - T.val e u u n ^ 2))) := by
  have hz' (w : V) : T.val e u p w = 0 := by rw [T.swap₂, hz]
  have hz₁ (w : V) : T.val e p w u = 0 := by rw [T.swap₃, hz]
  have hz₂ (w : V) : T.val e u w p = 0 := by rw [T.swap₃, hz']
  rw [Matrix.det_fin_three]
  simp [gram_entry, complementary, T.add₂, T.smul₂, hz, hz', hz₁, hz₂,
    T.swap₃ e p n p, T.swap₃ e u n u]
  ring

/-- The sign assertion (5.4) for e = p + r u in K. -/
def ContactSign (T : Polar) (p u : V) : Prop :=
  ∀ r : ℝ, (∀ w, T.val p u (p + r • u) w = 0) →
    OneSign (fun t => (hessian T (p + r • u) (p + t • u)).det)

private theorem cofactor_zero {T : Polar} {p u e : V} (n : V)
    (hz : ∀ w, T.val p u e w = 0)
    (hs : OneSign (fun t => (hessian T e (p + t • u)).det)) :
    T.val e u u u * T.complementary p n e = 0 := by
  let f := fun t : ℝ => ((columns p u n)ᵀ * hessian T e (p+t • u) * columns p u n).det
  have hf (t : ℝ) : f t = (columns p u n).det ^ 2 * (hessian T e (p+t • u)).det := by
    unfold f
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hsign : OneSign f := by
    rcases hs with h | h
    · left
      intro t
      rw [hf]
      exact mul_nonneg (sq_nonneg _) (h t)
    · right
      intro t
      rw [hf]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h t)
  have hz' (w : V) : T.val e p u w = 0 := by rw [T.swap₁, T.swap₂, hz]
  exact extremum_zero hsign (T.cofactor_expansion p u n e hz')

/-- Lemma 5.7. Use (5.5) at r = 0, 1, −1 with a nonzero cofactor at p. -/
theorem identity_of_sign {T : Polar} {p u n : V} (hs : T.SemidefiniteKernels)
    (hpu : u ∈ T.polarKernel p) (hd : T.complementary p n p ≠ 0)
    (hsgn : T.ContactSign p u) : T.ContactIdentity p u := by
  have h₀ (w : V) : T.val p u p w = 0 := by
    rw [T.swap₂]
    exact hpu w
  have hμ : T.val p u u u = 0 := by
    have hz : OneSign (fun t => (hessian T p (p + t • u)).det) := by
      simpa using hsgn 0 (by simpa using h₀)
    exact (mul_eq_zero.mp (cofactor_zero n h₀ hz)).resolve_right hd
  have hu := isotropic (hs p u hpu) hμ
  have hz (r : ℝ) (w : V) : T.val p u (p+r • u) w = 0 := by
    rw [T.add₃, T.smul₃, h₀, hu, mul_zero, zero_add]
  have hp (w : V) : T.val u p p w = 0 := by rw [T.swap₁, h₀]
  have hprod (r : ℝ) : r * T.val u u u u *
      (T.complementary p n p + r*(T.val p p p p * T.val u p n n)) = 0 := by
    have h := cofactor_zero n (hz r) (hsgn r (hz r))
    simp only [complementary, T.add₁, T.smul₁, hμ, hp, mul_zero, add_zero, zero_add] at h
    unfold complementary
    linear_combination h
  have hu₄ : T.val u u u u = 0 := by
    have hz' : T.val u u u u * T.complementary p n p = 0 := by
      linear_combination (hprod 1) / 2 - (hprod (-1)) / 2
    exact (mul_eq_zero.mp hz').resolve_right hd
  intro a b _
  rw [T.add₁, T.smul₁, T.smul₁, hμ, hu₄, mul_zero, mul_zero, zero_add]

theorem coord_map {p u n : V} (v : V) :
    Matrix.toLin' (columns p u n) v = v 0 • p + v 1 • u + v 2 • n := by
  rw [Matrix.toLin'_apply]
  funext i
  simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem unique_coordinates {p u n : V} (fr : Frame p u n) :
    Function.Injective (Matrix.toLin' (columns p u n)) := by
  apply LinearMap.injective_iff_surjective.mpr
  intro X
  obtain ⟨a,b,c,h⟩ := fr.expand X
  refine ⟨![a,b,c], ?_⟩
  rw [coord_map]
  exact h.symm

/-- Rank two makes the cofactor taken in the complement to u nonzero.
We prove this by exhibiting a second kernel direction if it vanishes. -/
theorem complementary_ne {T : Polar} {p u n : V} (fr : Frame p u n)
    (hpu : u ∈ T.polarKernel p)
    (hdim : Module.finrank ℝ (T.polarKernel p) ≤ 1) :
    T.complementary p n p ≠ 0 := by
  have hle : Submodule.span ℝ ({u} : Set V) ≤ T.polarKernel p :=
    Submodule.span_le.mpr (by
      intro x hx
      have hxu : x = u := Set.mem_singleton_iff.mp hx
      rw [hxu]
      exact hpu)
  have he := Submodule.eq_of_le_of_finrank_le hle
    (by
      rw [finrank_span_singleton fr.second]
      exact hdim)
  let A := T.val p p p p
  let B := T.val p p p n
  let C := T.val p p n n
  have h₁ (w : V) : T.val p p w u = 0 := by
    rw [T.swap₃]
    exact hpu w
  have test (x y : ℝ) (hx : x*A+y*B = 0) (hy : x*B+y*C = 0) : x = 0 ∧ y = 0 := by
    have hk : x • p + y • n ∈ T.polarKernel p := by
      have hp : T.val p p (x • p + y • n) p = 0 := by
        rw [T.add₃, T.smul₃, T.smul₃, T.swap₃ p p n p]
        exact hx
      have hn : T.val p p (x • p + y • n) n = 0 := by
        rw [T.add₃, T.smul₃, T.smul₃]
        exact hy
      intro w
      obtain ⟨a,b,c,rfl⟩ := fr.expand w
      simp only [T.add₄, T.smul₄, hp, hn, h₁, mul_zero, zero_add]
    rw [← he] at hk
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hk
    have hv : (![x,0,y] : V) = ![0,z,0] := by
      apply unique_coordinates fr
      rw [coord_map, coord_map]
      simp [hz]
    exact ⟨congrFun hv 0, congrFun hv 2⟩
  intro hd
  change A*C-B^2 = 0 at hd
  have hAB := test (-B) A (by ring) (by linear_combination hd)
  have h := test 1 0 (by simp [hAB.2]) (by
    have hB := neg_eq_zero.mp hAB.1
    simp [hB])
  exact one_ne_zero h.1

/-- Proposition 5.8 from the contact signs in the two orders, using Lemma 5.7. -/
theorem no_kernel_of_sign {T : Polar} {p u n : V}
    (fr : Frame p u n) (hs : T.SemidefiniteKernels)
    (hpu : u ∈ T.polarKernel p)
    (hp : ∀ v, T.B p v = 0 → ∃ c : ℝ, c • p = v)
    (hu : ∀ v, T.B u v = 0 → ∃ c : ℝ, c • u = v)
    (hf : T.ContactSign p u) (hr : p ∈ T.polarKernel u → T.ContactSign u p) :
    False := by
  have h₁ := complementary_ne fr hpu (T.kernel_dimension p fr.first (hs p) hp).2
  apply contact_contradiction fr hs hpu hp hu (identity_of_sign hs hpu h₁ hf)
  intro hup
  have fr' : Frame u p n := by
    refine ⟨fr.second, fr.first, fr.opposite, fr.independent, ?_⟩
    intro w
    obtain ⟨a,b,c,h⟩ := fr.expand w
    exact ⟨b,a,c,by rw [add_comm (b • u) (a • p), ← h]⟩
  have h₂ := complementary_ne fr' hup (T.kernel_dimension u fr.second (hs u) hu).2
  exact identity_of_sign hs hup h₂ (hr hup)

end TernaryQuartics.Polar
