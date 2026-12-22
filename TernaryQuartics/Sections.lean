import TernaryQuartics.Alternative
import TernaryQuartics.Density
import TernaryQuartics.Semidefinite

/-!
# The geometric alternative on a special line

Proof of Theorem 1.6 for a form with a special line. A regular point from Lemma 5.2 gives the
orientation in Lemma 5.3, hence both sign conditions needed for the radial kernel argument.
-/

noncomputable section
namespace TernaryQuartics
open Spectral

/-- Proof of Theorem 1.6 for a special line, using Lemma 5.2 to orient the determinants. -/
theorem alternative_of_regular {T : Polar} (hline : SpecialLine T)
    (hreg : ¬ MixedZero T → ∃ p, (hessian T p p).det ≠ 0) :
    MixedZero T ∨ RegularTrisecant T := by
  by_cases hm : MixedZero T
  · exact .inl hm
  obtain ⟨p,hp⟩ := hreg hm
  have rule (ht : ¬ RegularTrisecant T) : ∀ e, T.Orients e :=
    orientation_from_regular T p hp (fun e k ha hr => ht ⟨e,k,ha,hr⟩)
  have hs (ht : ¬ RegularTrisecant T) := T.semidefinite_of_orientation (rule ht)
  apply alternative_of_signs hline hs
  intro _ ht a u n fr hu
  exact Polar.contactSign_of_orientation fr (hs ht) hu
    (Polar.proportional hm fr.first) (Polar.proportional hm fr.second) (rule ht)

end TernaryQuartics
