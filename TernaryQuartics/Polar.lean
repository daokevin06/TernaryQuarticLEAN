import TernaryQuartics.Basic

/-!
# Symmetric polarization

Definition 1.3 and (1.1). Symmetry is encoded by adjacent transpositions. The functional
version of Theorem 1.2 uses the diagonal of a symmetric four-linear form.
-/

noncomputable section
namespace TernaryQuartics

structure Polar where
  val : V → V → V → V → ℝ
  add₁ : ∀ a b x y z, val (a+b) x y z = val a x y z + val b x y z
  smul₁ : ∀ (c : ℝ) a x y z, val (c • a) x y z = c * val a x y z
  swap₁ : ∀ a b x y, val a b x y = val b a x y
  swap₂ : ∀ a b x y, val a b x y = val a x b y
  swap₃ : ∀ a b x y, val a b x y = val a b y x

namespace Polar
variable (T : Polar)

def form (x : V) : ℝ := T.val x x x x
def cubic (e x : V) : ℝ := T.val e x x x
def B (u v : V) : V → V → ℝ := T.val u v

theorem add₂ (a b c y z : V) :
    T.val a (b+c) y z = T.val a b y z + T.val a c y z := by
  rw [T.swap₁, T.add₁, T.swap₁ b, T.swap₁ c]

theorem add₃ (a b c d z : V) :
    T.val a b (c+d) z = T.val a b c z + T.val a b d z := by
  rw [T.swap₂, T.add₂, T.swap₂ a c, T.swap₂ a d]

theorem add₄ (a b c d e : V) :
    T.val a b c (d+e) = T.val a b c d + T.val a b c e := by
  rw [T.swap₃, T.add₃, T.swap₃ a b d, T.swap₃ a b e]

theorem smul₂ (r : ℝ) (a b y z : V) :
    T.val a (r • b) y z = r * T.val a b y z := by
  rw [T.swap₁, T.smul₁, T.swap₁ b]

theorem smul₃ (r : ℝ) (a b c z : V) :
    T.val a b (r • c) z = r * T.val a b c z := by
  rw [T.swap₂, T.smul₂, T.swap₂ a c]

theorem smul₄ (r : ℝ) (a b c d : V) :
    T.val a b c (r • d) = r * T.val a b c d := by
  rw [T.swap₃, T.smul₃, T.swap₃ a b d]

/-- The multilinear expansion (1.1). -/
theorem line (x e : V) (r : ℝ) :
    T.form (x + r • e) = T.form x + 4*r*T.cubic e x +
      6*r^2*T.val e e x x + 4*r^3*T.cubic x e + r^4*T.form e := by
  simp only [form, cubic, T.add₁, T.add₂, T.add₃, T.add₄,
    T.smul₁, T.smul₂, T.smul₃, T.smul₄, T.swap₁, T.swap₂, T.swap₃]
  ring

theorem cubic_line (x e : V) (r : ℝ) :
    T.cubic e (x + r • e) =
      T.cubic e x + 3*r*T.val e e x x + 3*r^2*T.cubic x e + r^3*T.form e := by
  simp only [form, cubic, T.add₂, T.add₃, T.add₄,
    T.smul₂, T.smul₃, T.smul₄, T.swap₁, T.swap₂, T.swap₃]
  ring

/-- The exact three-value integration identity in Lemma 4.5, obtained by expanding the quartic
and cubic. -/
theorem integrate (x e : V) (r : ℝ) :
    T.form (x + r • e) - T.form x = 2*r / 3 *
      (T.cubic e x + 4 * T.cubic e (x + (r/2) • e) + T.cubic e (x + r • e)) := by
  rw [T.line, T.cubic_line, T.cubic_line]
  ring

end Polar

/-- The diagonal representation of Definition 1.3. -/
def IsQuartic (F : V → ℝ) : Prop := ∃ T : Polar, F = T.form

/-- The two clauses of Theorem 1.2 for functions, with the witness quantified existentially.
-/
def MaximumRankSeven : Prop :=
  (∀ F : V → ℝ, IsQuartic F → HasLength F 7) ∧
    (∃ F : V → ℝ, IsQuartic F ∧ HasLength F 7 ∧ ¬ HasLength F 6)

end TernaryQuartics
