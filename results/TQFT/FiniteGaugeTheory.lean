module

public import CatLib.TQFT.GaugeSphere
public import CatLib.TQFT.GaugeTorus
public import CatLib.TQFT.MonodromyTrace

/-!
# Untwisted finite gauge theory

For a connected based space with finitely many `G`-holonomies the partition
function is `Z(X) = |Hom(π₁ X,G)| / |G|`. The state space consists of
functions on conjugacy classes of holonomies. The product and sphere
calculations use the fundamental groups of actual topological spaces.
-/

open CatLib.TQFT CatLib.TQFT.FiniteGauge

/-! ## Fields and groupoid cardinality

Each isomorphism class contributes `1 / |Aut(ρ)|`. The invariant depends
only on the homotopy type of the based component.
-/
#check Fields
#check State
#check invariant
#check partition_eq_sum
#check invariant_basepoint
#check invariant_homotopyEquiv
#check finite_hom_of_fg

/-! ## Trace and monodromy

Restriction to `X` and the holonomy in the circle direction give
`Z(X × S¹) = Tr(id : V(X) → V(X))`. For general monodromy the trace
theorem uses the presentation `Γ ⋊ₑ ℤ` with `t a t⁻¹ = e(a)`.
-/
#check fundamentalCircleProd
#check circleHolonomy
#check invariant_prod_circle
#check trace_identity
#check stateRepresentation
#check stateRepresentation_inner
#check twistedBurnside_trace
#check monodromyHolonomy
#check changeStableLetter
#check monodromy_trace
#check invariant_of_monodromy

/-! ## Vacuum and tori

For every finite group, `Z(S³) = |G|⁻¹` and `Z(S² × S¹) = 1`. On `T³`
one counts commuting triples. For abelian `G` this gives `|G|²`.
-/
#check simplyConnectedSpace_of_two_open
#check simplyConnectedSpace_unitSphere
#check sphereState
#check invariant_threeSphere
#check invariant_twoSphere_circle
#check basedTorusFields
#check invariant_torus
#check torus_state_finrank
#check torus_state_finrank_comm
#check invariant_threeTorus_comm
