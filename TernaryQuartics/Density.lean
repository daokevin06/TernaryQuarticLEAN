import TernaryQuartics.SmoothSign
import TernaryQuartics.Orientation

/-!
# From the oriented determinant to the contact sign

Lemma 5.6 and (5.4). Work in K = ker B(p,u). Extend the sign conclusion across the zero sets
of the complementary minor and the linear factor in turn.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace TernaryQuartics.Polar
open Spectral

private def inK (T : Polar) (p u e : V) : Prop := ∀ w, T.val p u e w = 0

private theorem inK.swap {T : Polar} {p u e : V} (he : inK T p u e) (w : V) :
    T.val e u p w = 0 := by
  rw [T.swap₂, T.swap₁, T.swap₂, he w]

private def pairTrace (T : Polar) (u n e : V) := T.val e u u u + T.val e u n n

/-- A singular real symmetric two-by-two matrix with trace zero vanishes. -/
private theorem trace_test {T : Polar} {p u n e : V} (fr : Frame p u n)
    (hi : Function.Injective (T.mixedMap u)) (he : inK T p u e)
    (hd : T.smoothMinor u n e = 0) (ht : pairTrace T u n e = 0) : e = 0 := by
  unfold smoothMinor at hd
  unfold pairTrace at ht
  have hsq : T.val e u u u ^ 2 + T.val e u u n ^ 2 = 0 := by
    linear_combination T.val e u u u * ht - hd
  have ha : T.val e u u u = 0 := by nlinarith [sq_nonneg (T.val e u u n)]
  have hb : T.val e u u n = 0 := by nlinarith [sq_nonneg (T.val e u u u)]
  have hc : T.val e u n n = 0 := by linarith only [ha,ht]
  have hz (w : V) : T.val e u w p = 0 := by rw [T.swap₃, he.swap]
  apply hi
  rw [map_zero]
  funext x y
  change T.val u e x y = 0
  rw [T.swap₁]
  obtain ⟨a,b,c,rfl⟩ := fr.expand x
  obtain ⟨d,f,g,rfl⟩ := fr.expand y
  simp only [T.add₃,T.add₄,T.smul₃,T.smul₄,he.swap,hz,ha,hb,hc,
    T.swap₃ e u n u,mul_zero,zero_add]

/-- If all the minors were zero, trace would inject K into the real line,
so K would be spanned by p. But then the minor at p would be invertible. -/
private theorem some_minor {T : Polar} {p u n : V} (fr : Frame p u n)
    (hi : Function.Injective (T.mixedMap u)) (hp : inK T p u p) :
    ∃ v, inK T p u v ∧ T.smoothMinor u n v ≠ 0 := by
  by_contra! hd
  have ht : pairTrace T u n p ≠ 0 := fun h => fr.first (trace_test fr hi hp (hd p hp) h)
  have proportional (v : V) (hv : inK T p u v) : ∃ a : ℝ, a • p = v := by
    let c := -pairTrace T u n v / pairTrace T u n p
    have h₁ : inK T p u (v + c • p) := by
      intro w
      rw [T.add₃,T.smul₃,hv w,hp w,mul_zero,zero_add]
    have h₂ : pairTrace T u n (v + c • p) = 0 := by
      have h : c * pairTrace T u n p = -pairTrace T u n v := div_mul_cancel₀ _ ht
      unfold pairTrace at h ⊢
      rw [T.add₁,T.add₁,T.smul₁,T.smul₁]
      linear_combination h
    have hz := trace_test fr hi h₁ (hd _ h₁) h₂
    exact ⟨-c, by rw [neg_smul, ← eq_neg_of_add_eq_zero_left hz]⟩
  let A := T.val p u u u
  let B := T.val p u u n
  let C := T.val p u n n
  have test (x y : ℝ) (hx : x*A+y*B = 0) (hy : x*B+y*C = 0) : x = 0 ∧ y = 0 := by
    have hk : inK T p u (x • u + y • n) := by
      have hu : T.val p u (x • u + y • n) u = 0 := by
        rw [T.add₃,T.smul₃,T.smul₃,T.swap₃ p u n u]
        exact hx
      have hn : T.val p u (x • u + y • n) n = 0 := by
        rw [T.add₃,T.smul₃,T.smul₃]
        exact hy
      have hz (w : V) : T.val p u w p = 0 := by rw [T.swap₃,hp w]
      intro w
      obtain ⟨a,b,c,rfl⟩ := fr.expand w
      simp only [T.add₄,T.smul₄,hu,hn,hz,mul_zero,zero_add]
    obtain ⟨z,hz⟩ := proportional _ hk
    have hv : (![0,x,y] : V) = ![z,0,0] := by
      apply unique_coordinates fr
      rw [coord_map, coord_map]
      simp [hz]
    exact ⟨congrFun hv 1, congrFun hv 2⟩
  have h₀ : A*C - B^2 = 0 := hd p hp
  have hAB := test (-B) A (by ring) (by linear_combination h₀)
  have hB := neg_eq_zero.mp hAB.1
  exact one_ne_zero (test 1 0 (by simp [hAB.2]) (by simp [hB])).1

private def signedLine (T : Polar) (u e : V) : Prop :=
  OneSign (fun t : ℝ => (hessian T e (e+t • u)).det)

/-- Failure to have a single sign has two strict inequality witnesses. -/
private theorem failure_near_line {T : Polar} {e u : V} (v : V)
    (h : ¬ signedLine T u e) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ¬ signedLine T u (path e v t) := by
  unfold signedLine OneSign at h
  push_neg at h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  have cont (r : ℝ) : ContinuousAt (fun t =>
      (hessian T (path e v t) (path e v t + r • u)).det) 0 := by
    have h' := ((det_path T e v (r • u + e) (r • u + v)) 0 (Set.mem_univ _)).continuousAt
    simp only [path_add] at h'
    simpa only [add_comm (r • u)] using h'
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), (hessian T (path e v t) (path e v t + a • u)).det < 0 :=
    Filter.Tendsto.eventually_lt_const (by simpa only [path_start] using ha) (cont a)
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (hessian T (path e v t) (path e v t + b • u)).det :=
    Filter.Tendsto.eventually_const_lt (by simpa only [path_start] using hb) (cont b)
  filter_upwards [hl,hr] with t ht ht'
  rintro (hpos | hneg)
  · exact (not_lt_of_ge (hpos a)) ht
  · exact (not_lt_of_ge (hneg b)) ht'

/-- Extend a sign assertion over the zero locus of one polynomial factor.
A supplementary open condition can be retained during this extension. -/
private theorem extend_sign {T : Polar} {p u e v : V} (he : inK T p u e)
    (hv : inK T p u v) (f : V → ℝ) (hf : f v ≠ 0)
    (ha : AnalyticOnNhd ℝ (fun t => f (path e v t)) Set.univ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), inK T p u (path e v t) →
      f (path e v t) ≠ 0 → signedLine T u (path e v t)) : signedLine T u e := by
  by_contra bad
  have hz : (fun t => f (path e v t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [h,failure_near_line v bad] with t ht hbad
    have hk : inK T p u (path e v t) := by
      intro w
      rw [path,T.add₃,T.smul₃,T.smul₃,he w,hv w,mul_zero,mul_zero,zero_add]
    exact Classical.byContradiction (fun hn => hbad (ht hk hn))
  have hi := ha.eq_of_eventuallyEq analyticOnNhd_const hz
  apply hf
  simpa [path] using congrFun hi 1

/-- Lemma 5.6. Extend the sign across both exceptional sets to obtain (5.4). -/
theorem contactSign_of_orientation {T : Polar} {p u n : V} (fr : Frame p u n)
    (hs : T.SemidefiniteKernels) (hpu : u ∈ T.polarKernel p)
    (hp : ∀ v, T.B p v = 0 → ∃ c : ℝ, c • p = v)
    (hu : ∀ v, T.B u v = 0 → ∃ c : ℝ, c • u = v)
    (ho : ∀ e, T.Orients e) : T.ContactSign p u := by
  have hk : inK T p u p := by
    intro w
    rw [T.swap₂]
    exact hpu w
  obtain ⟨v,hv,hd⟩ := some_minor fr (T.kernel_dimension u fr.second (hs u) hu).1 hk
  have hn := complementary_ne fr hpu (T.kernel_dimension p fr.first (hs p) hp).2
  have hw : ∃ w : V, T.val p w p p ≠ 0 := by
    by_contra! hz
    have h₁ : T.val p p p n = 0 := by rw [T.swap₃, T.swap₂, hz]
    exact hn (by simp [complementary,h₁,hz p])
  obtain ⟨w,hw⟩ := hw
  have hgood (e : V) (he : inK T p u e) (hne : T.val e w p p ≠ 0) :
      signedLine T u e := by
    apply extend_sign he hv (T.smoothMinor u n) hd
    · intro t _
      simp only [smoothMinor,path,T.add₁,T.smul₁]
      fun_prop
    have hc : ContinuousAt (fun t => T.val (path e v t) w p p) 0 := by
      simp only [path,T.add₁,T.smul₁]
      fun_prop
    have he' : T.val (path e v 0) w p p ≠ 0 := by rwa [path_start]
    filter_upwards [hc.eventually_ne he'] with t ht
    intro h₁ h₂
    exact T.oneSign_of_smooth _ p u n w (ho _) h₁.swap h₂ ht
  intro r hr
  have hline : signedLine T u (p+r • u) := by
    apply extend_sign (T := T) (p := p) (u := u) (e := p + r • u)
      hr hk (fun X => T.val X w p p) hw
    · intro t _
      simp only [path,T.add₁,T.smul₁]
      fun_prop
    exact Filter.Eventually.of_forall (fun _ => hgood _)
  have translate (t : ℝ) : p+r • u+(t-r) • u = p+t • u := by
    rw [add_assoc, ← add_smul, show r+(t-r)=t by ring]
  rcases hline with h | h
  · left
    intro t
    simpa only [translate] using h (t-r)
  · right
    intro t
    simpa only [translate] using h (t-r)

end TernaryQuartics.Polar
