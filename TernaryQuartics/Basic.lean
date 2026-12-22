import Mathlib

/-!
# Real Waring decompositions

Definition 1.1. The same weights and linear forms work for every input. Concatenation adds
lengths and zero weights allow padding.
-/

noncomputable section
namespace TernaryQuartics

abbrev V := Fin 3 → ℝ

/-- Definition 1.1. The linear form with coefficient vector a. -/
def lin (a x : V) : ℝ := a 0 * x 0 + a 1 * x 1 + a 2 * x 2

theorem lin_add (a b x : V) : lin (a + b) x = lin a x + lin b x := by
  simp only [lin, Pi.add_apply]
  ring

theorem lin_smul (c : ℝ) (a x : V) : lin (c • a) x = c * lin a x := by
  simp only [lin, Pi.smul_apply, smul_eq_mul]
  ring

/-- Definition 1.1. The same n coefficients and linear forms work for every x. -/
def HasLength (F : V → ℝ) (n : ℕ) : Prop :=
  ∃ (c : Fin n → ℝ) (a : Fin n → V), ∀ x, F x = ∑ i, c i * (lin (a i) x)^4

/-- After Definition 1.1. Concatenating two decompositions adds their lengths. -/
theorem HasLength.add {F G : V → ℝ} {m n : ℕ}
    (hf : HasLength F m) (hg : HasLength G n) :
    HasLength (fun x => F x + G x) (m + n) := by
  obtain ⟨c, a, hc⟩ := hf
  obtain ⟨d, b, hd⟩ := hg
  refine ⟨Fin.append c d, Fin.append a b, fun x => ?_⟩
  simp [Fin.sum_univ_add, hc, hd]

theorem zero_length (n : ℕ) : HasLength (fun _ => 0) n := by
  refine ⟨0, 0, fun x => ?_⟩
  simp

/-- After Definition 1.1. Zero coefficients allow padding to any larger length. -/
theorem HasLength.mono {F : V → ℝ} {m n : ℕ}
    (h : HasLength F m) (hle : m ≤ n) : HasLength F n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa using h.add (zero_length k)

theorem single (c : ℝ) (a : V) :
    HasLength (fun x => c * lin a x ^ 4) 1 := by
  exact ⟨fun _ => c, fun _ => a, fun x => by simp⟩

end TernaryQuartics
