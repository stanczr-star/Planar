import MichieKing

/-!
# Selected statements in manuscript order

Run `lake env lean Guide.lean` for the full types, including hypotheses.
In an editor use Go to Definition to follow a proof to its source.
-/

open MichieKing

-- §2. Kinetic moments, vacuum, entropy and interaction.
#check Pressure.P_vacuum
#check Pressure.r_comparison
#check Pressure.F_support
#check Entropy.MT
#check Entropy.coercivity
#check Entropy.subcritical

-- §§3–4. Regularization, dissipation and uniform bounds.
#check first_ratio
#check Balance.energy_identity
#check L2Estimate.uniform_second_moment
#check Iteration.density_bound_of_comparison

-- §5. Primitive, limits of the weak formulation and boundary condition.
#check Second.entropy_second
#check Second.uniform
#check WeakLimit.Equation
#check Cylinder.Solves
#check Cylinder.exists_limit
#check Boundary.tested_limit

-- §6. Difference energy for the two laws.
#check Uniqueness.Energy
#check Uniqueness.constant_zero
#check Secant.mobility_secant
#check Secant.inverse_energy_zero

-- §7. Dissipation fields, moving times and gradients.
#check Dissipation.normalized_limit
#check Dissipation.cut_agreement
#check Tangent.moving_energy_strong
#check Gradient.Identity
#check Gradient.strong_gradient

-- §8. The comparison profiles and the omega-limit set.
#check Omega.goodTime_selector
#check Omega.extracts_of_windows
#check Omega.largeTime
