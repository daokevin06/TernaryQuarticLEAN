import TernaryQuartics

/-! The main proof must have no extra hypotheses. This ascription checks
the bound and its attainment directly, without relying on the name of
the proposition. Each dependency report is checked by scripts/check.sh. -/

open TernaryQuartics

example : (∀ F : V → ℝ, IsQuartic F → HasLength F 7) ∧
    (∃ F : V → ℝ, IsQuartic F ∧ HasLength F 7 ∧ ¬ HasLength F 6) :=
  maximum_rank_seven

example (n : ℕ) : HasLength (fun x => (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2)^2) n ↔ 7 ≤ n :=
  witness_exact n

#print axioms TernaryQuartics.HasLength.add
#print axioms TernaryQuartics.HasLength.mono
#print axioms TernaryQuartics.square_diagonal
#print axioms TernaryQuartics.witness_not_six
#print axioms TernaryQuartics.witness_exact
#print axioms TernaryQuartics.sharpness
#print axioms TernaryQuartics.mixed_seven
#print axioms TernaryQuartics.binary_moving
#print axioms TernaryQuartics.Spectral.cubes
#print axioms TernaryQuartics.three_collinear
#print axioms TernaryQuartics.exclude_node
#print axioms TernaryQuartics.Polar.mixed_bound
#print axioms TernaryQuartics.Polar.contact_contradiction
#print axioms TernaryQuartics.Polar.exclude_triple_section
#print axioms TernaryQuartics.Spectral.cyclic_cubes
#print axioms TernaryQuartics.Moving.seven
#print axioms TernaryQuartics.Spectral.trisecant_cubes
#print axioms TernaryQuartics.Polar.rotated_triangle
#print axioms TernaryQuartics.Spectral.simple_root
#print axioms TernaryQuartics.Polar.tangent_square
#print axioms TernaryQuartics.Polar.trisecant_of_square_section
#print axioms TernaryQuartics.Polar.identity_of_sign
#print axioms TernaryQuartics.Spectral.orientation_at_regular
#print axioms TernaryQuartics.alternative_of_signs
#print axioms TernaryQuartics.Spectral.cyclic_seven
#print axioms TernaryQuartics.Polar.oneSign_of_smooth
#print axioms TernaryQuartics.Spectral.Good.noncyclic
#print axioms TernaryQuartics.Polar.contactSign_of_orientation
#print axioms TernaryQuartics.Polar.semidefinite_of_orientation
#print axioms TernaryQuartics.Spectral.noncyclic_tangent
#print axioms TernaryQuartics.alternative_of_regular
#print axioms TernaryQuartics.square_bilinear
#print axioms TernaryQuartics.Spectral.regular_seven
#print axioms TernaryQuartics.Polar.exists_regular
#print axioms TernaryQuartics.spin_zero
#print axioms TernaryQuartics.line_section
#print axioms TernaryQuartics.geometric_alternative
#print axioms TernaryQuartics.upper_bound
#print axioms TernaryQuartics.maximum_rank_seven
#print axioms TernaryQuartics.isQuartic_of_homogeneous
#print axioms TernaryQuartics.polynomialLength_iff
#print axioms TernaryQuartics.polynomial_upper_bound
#print axioms TernaryQuartics.polynomial_maximum_rank_seven
