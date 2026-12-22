import TernaryQuartics.Alternative
import TernaryQuartics.Semidefinite

/-!
# Existence of a regular direction

Lemma 5.2. Compare two coefficients of the Gram determinant at a point off the quartic. The
identities in (5.1) give a regular direction unless the mixed polar vanishes on an independent
pair.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace TernaryQuartics.Polar
open Spectral

private def AllSingular (T : Polar) : Prop := ∀ p, (hessian T p p).det = 0

private theorem cancel_parameter (g : ℝ → ℝ) (hc : Continuous g)
    (h : ∀ t : ℝ, t * g t = 0) : ∀ t : ℝ, g t = 0 := by
  have away (t : ℝ) (ht : t ≠ 0) := (mul_eq_zero.mp (h t)).resolve_left ht
  intro t
  by_cases ht : t = 0
  · subst t
    have hh : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := hc.continuousAt.continuousWithinAt
    have he : g =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
      have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      filter_upwards [pos] with t ht
      exact away t ht.ne'
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' he.symm)
  · exact away t ht

/-- The entries in the last column have orders 2, 1, 1. If the last
entry has order at least 2, the second coefficient also simplifies. -/
private theorem determinant_jets (A B C : ℝ → ℝ) (d m f j k : ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (h : ∀ t : ℝ, (A t * C t - (B t)^2) * (t*(2*j+t*k)) +
      2*B t*(t^2*d)*(t*(2*m+t*f)) - A t*(t*(2*m+t*f))^2 - C t*(t^2*d)^2 = 0) :
    (A 0 * C 0 - (B 0)^2) * j = 0 ∧
      (j = 0 → (A 0 * C 0 - (B 0)^2) * k = 4 * A 0 * m^2) := by
  let g := fun t => (A t * C t - (B t)^2) * k +
    2*B t*t*d*(2*m+t*f) - A t*(2*m+t*f)^2 - C t*t^2*d^2
  have cg : Continuous g := by
    unfold g
    fun_prop
  have first := cancel_parameter (fun t => (A t * C t - (B t)^2) * (2*j) + t*g t)
    (by fun_prop) (by
      intro t
      unfold g
      linear_combination h t)
  constructor
  · linear_combination (first 0) / 2
  · intro hz
    have second := cancel_parameter g cg (by simpa [hz] using first)
    have h0 := second 0
    unfold g at h0
    linear_combination h0

private theorem gram_singular {T : Polar} (hs : T.AllSingular) (y p u n : V) :
    (T.val y y p p * T.val y y u u - T.val y y p u ^ 2) * T.val y y n n +
      2*T.val y y p u*T.val y y p n*T.val y y u n -
      T.val y y p p * T.val y y u n ^ 2 - T.val y y u u * T.val y y p n ^ 2 = 0 := by
  have hd : ((columns p u n)ᵀ * hessian T y y * columns p u n).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, hs y, mul_zero, zero_mul]
  rw [Matrix.det_fin_three] at hd
  simp [gram_entry, T.swap₃ y y u p, T.swap₃ y y n p, T.swap₃ y y n u] at hd
  linear_combination hd

private theorem change_base (T : Polar) (p x a b : V) (t : ℝ) :
    T.val (p+t • x) (p+t • x) a b =
    T.val p p a b + t * (2*T.val p x a b + t*T.val x x a b) := by
  simp only [T.add₁, T.add₂, T.smul₁, T.smul₂, T.swap₁ x p a b]
  ring

/-- The two coefficient identities (5.1). The arguments u and x need not complete a basis with
p,n. -/
private theorem jets {T : Polar} (hs : T.AllSingular) {p n : V}
    (hk : n ∈ T.polarKernel p) (u x : V) :
    T.complementary p u p * T.val p x n n = 0 ∧
      (T.val p x n n = 0 →
        T.complementary p u p * T.val x x n n =
          4 * T.val p p p p * (T.val p x u n)^2) := by
  let E := fun a b : V => fun t : ℝ => T.val (p+t • x) (p+t • x) a b
  have hc (a b : V) : Continuous (E a b) := by
    simp only [E, change_base]
    fun_prop
  have hn (y : V) : T.val p p y n = 0 := by rw [T.swap₃, hk y]
  have hx : T.val p x p n = 0 := by rw [T.swap₂, hn]
  have hd (t : ℝ) : E p n t = t^2*T.val x x p n := by
    unfold E
    rw [change_base, hn, hx]
    ring
  have hf (a : V) (t : ℝ) : E a n t = t*(2*T.val p x a n + t*T.val x x a n) := by
    unfold E
    rw [change_base, hn, zero_add]
  have h := determinant_jets (E p p) (E p u) (E u u)
    (T.val x x p n) (T.val p x u n) (T.val x x u n) (T.val p x n n) (T.val x x n n)
    (hc p p) (hc p u) (hc u u) (by
      intro t
      rw [← hf n, ← hf u, ← hd]
      exact gram_singular hs (p+t • x) p u n)
  simpa [E, complementary] using h

/-- If all complementary minors vanish, then the mixed polar cannot
have a pair of real null directions with nonzero mutual pairing. -/
private theorem semi_of_zero_minors {T : Polar} (hs : T.AllSingular) {p n : V}
    (ha : T.val p p p p ≠ 0) (hk : n ∈ T.polarKernel p)
    (hd : ∀ u, T.complementary p u p = 0) : Semi (T.B p n) := by
  have test (x : V) (hx : T.val p n x n = 0) (u : V) : T.val p n x u = 0 := by
    have h := (jets hs hk u x).2 (by rw [T.swap₂, hx])
    rw [hd, zero_mul, T.swap₃ p x u n, T.swap₂ p x n u] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero (by norm_num) ha))
  by_contra h
  obtain ⟨u,v,hu,hv,hm⟩ := null_pair T p n h
  let a := T.val p n u n
  let b := T.val p n v n
  have hx : T.val p n (b • u + (-a) • v) n = 0 := by
    rw [T.add₃, T.smul₃, T.smul₃]
    unfold a b
    ring
  have he := test _ hx v
  rw [T.add₃, T.smul₃, T.smul₃, hv, mul_zero, add_zero] at he
  have hb : b = 0 := (mul_eq_zero.mp he).resolve_right hm
  exact hm ((T.swap₃ p n u v).trans (test v hb u))

private theorem frame_at_kernel {T : Polar} {p n : V}
    (ha : T.val p p p p ≠ 0) (hn : n ≠ 0) (hk : n ∈ T.polarKernel p) :
    ∃ u, Frame p n u := by
  have hp : p ≠ 0 := by
    intro h
    apply ha
    simpa only [h, zero_smul, zero_mul] using T.smul₁ 0 p p p p
  have opp (c : ℝ) : c • n ≠ p := by
    intro he
    apply ha
    calc
      _ = T.val p p (c • n) p := by rw [he]
      _ = 0 := by rw [T.smul₃, hk p, mul_zero]
  have line (c : ℝ) : c • p ≠ n := by
    intro he
    have hc : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at he
      exact hn he.symm
    exact opp c⁻¹ (by rw [← he, inv_smul_smul₀ hc])
  obtain ⟨u,a,b,c,hc⟩ := independent_frame p n (linearIndependent_fin2.mpr ⟨hn,opp⟩)
  exact ⟨u, hp, hn, line, opp, fun x => ⟨lin a x, lin b x, lin c x, hc x⟩⟩

private theorem frame_zero {T : Polar} {p n u : V} (fr : Frame p n u) (v : V)
    (hp : ∀ y, T.val n v p y = 0) (hn : ∀ y, T.val n v n y = 0)
    (hu : T.val n v u u = 0) : T.B n v = 0 := by
  funext x y
  change T.val n v x y = 0
  obtain ⟨a,b,c,rfl⟩ := fr.expand x
  obtain ⟨d,f,g,rfl⟩ := fr.expand y
  simp only [T.add₃, T.add₄, T.smul₃, T.smul₄, hp, hn, hu, T.swap₃ n v u p,
    T.swap₃ n v u n, mul_zero, add_zero]

/-- If one complementary minor is nonzero, the first coefficient forces
B(n,p) to kill n. The second coefficient then forces B(n,n) to kill n.
Both forms already kill p, so both factor through the same real line. -/
private theorem nonzero_minor_false {T : Polar} (hs : T.AllSingular)
    (hm : ¬ MixedZero T) {p n u : V} (fr : Frame p n u)
    (ha : T.val p p p p ≠ 0) (hk : n ∈ T.polarKernel p)
    (w : V) (hd : T.complementary p w p ≠ 0) : False := by
  have h₁ (x : V) : T.val p x n n = 0 :=
    (mul_eq_zero.mp (jets hs hk w x).1).resolve_left hd
  have h₂ (x : V) : T.val n p p x = 0 := by rw [T.swap₁, T.swap₂, hk x]
  have h₃ (x : V) : T.val n p n x = 0 := by rw [T.swap₁, T.swap₃, T.swap₂, h₁]
  have h₄ (x : V) : T.val n n p x = 0 := by rw [T.swap₂, h₃]
  have aux (x : V) := (jets hs hk w x).2 (h₁ x)
  have h₅ (x : V) : T.val n n n x = 0 := by
    have hh : T.val p n w n = 0 := by rw [T.swap₂, h₁]
    have h : T.complementary p w p * (2 * T.val n n n x) = 0 := by
      have hsum := aux (n+x)
      have hn := aux n
      have hx := aux x
      simp only [T.add₁, T.add₂, hh, zero_add, T.swap₁ x n n n] at hsum hn
      rw [T.swap₃ n n n x, T.swap₂ n n x n]
      linear_combination hsum - hn - hx
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)).resolve_left two_ne_zero
  have hm' : T.val n p u u ≠ 0 := by
    intro h
    obtain ⟨c,hc⟩ := proportional hm fr.second p (frame_zero fr p h₂ h₃ h)
    exact fr.opposite c hc
  have hc : T.val n n u u ≠ 0 := by
    intro hz
    have h := (jets hs hk u u).2 (h₁ u)
    rw [T.swap₂ u u n n, T.swap₁ u n u n, T.swap₃ n u u n, T.swap₂ n u n u, hz,
      mul_zero, T.swap₃ p u u n, T.swap₂ p u n u, T.swap₁ p n u u] at h
    exact (mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 hm')) h.symm
  let t := -T.val n p u u / T.val n n u u
  have hz : T.B n (p + t • n) = 0 := by
    apply frame_zero fr
    · intro y
      rw [T.add₂, T.smul₂, h₂, h₄, mul_zero, zero_add]
    · intro y
      rw [T.add₂, T.smul₂, h₃, h₅, mul_zero, zero_add]
    · rw [T.add₂, T.smul₂]
      unfold t
      rw [div_mul_cancel₀ _ hc, add_neg_cancel]
  obtain ⟨c,hcc⟩ := proportional hm fr.second _ hz
  exact fr.opposite (c-t) (by rw [sub_smul, hcc, add_sub_cancel_right])

/-- Polarization of the identically zero quartic. -/
private theorem point_off {T : Polar} (hm : ¬ MixedZero T) : ∃ p, T.form p ≠ 0 := by
  by_contra! hz
  have pair (x y : V) : T.val x x y y = 0 := by
    have h := T.line y x 1
    have k := T.line y x (-1)
    simp only [hz] at h k
    linarith only [h, k]
  have triple (x y z : V) : T.val x y z z = 0 := by
    have h := pair (x+y) z
    rw [T.add₁, T.add₂, T.add₂, pair, pair, T.swap₁ y x z z] at h
    linarith only [h]
  apply hm
  refine ⟨![1,0,0], ![0,1,0], linearIndependent_fin2.mpr ⟨?_,?_⟩, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · intro c h
    have h0 := congrFun h 0
    simp at h0
  · intro x y
    have h := triple ![1,0,0] ![0,1,0] (x+y)
    rw [T.add₃, T.add₄, T.add₄, triple, triple, T.swap₃ _ _ y x] at h
    linarith only [h]

/-- Lemma 5.2. A single invertible quadratic polar exists in the absence of an independent
mixed zero. -/
theorem exists_regular {T : Polar} (hm : ¬ MixedZero T) :
    ∃ p, (hessian T p p).det ≠ 0 := by
  by_contra! hs
  obtain ⟨p,ha⟩ := point_off hm
  obtain ⟨n,hn,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hs p)
  have hk : n ∈ T.polarKernel p := by
    intro x
    rw [hessian_eval, hker]
    simp [lin]
  obtain ⟨u,fr⟩ := frame_at_kernel ha hn hk
  by_cases hd : ∃ w, T.complementary p w p ≠ 0
  · obtain ⟨w,hw⟩ := hd
    exact nonzero_minor_false hs hm fr ha hk w hw
  push_neg at hd
  have semi (y : V) (hy : y ∈ T.polarKernel p) : Semi (T.B p y) :=
    semi_of_zero_minors hs ha hy hd
  have dim := (T.kernel_dimension p fr.first semi (proportional hm fr.first)).2
  exact complementary_ne fr hk dim (hd u)

end TernaryQuartics.Polar
