/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:13:35 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.TensorCategory.Extension.InvertibleCoefficients
public import CatLib.TensorCategory.Extension.CoefficientTransport
public import CatLib.TensorCategory.Extension.ComparisonClasses

/-! # The obstruction with coefficients in invertible objects

For a nondegenerate braided fusion category `B`, the monodromy isomorphism
`Inv(B) ≃ Aut⊗(𝟭 B)` is equivariant for the action of braided
autoequivalences. Consequently an outer braided action `ρ` has a canonical
obstruction `O₃(ρ) ∈ H³(G, Inv(B))`. Vanishing is equivalent to the
existence of an actual braided categorical action inducing `ρ`.

The coefficient action is `g · [X] = [T_g(X)]` for any representatives
`T_g`. We also identify a representative three-cocycle obtained by applying
inverse monodromy to the defect of arbitrary multiplication comparisons.
See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory MonoidalCategory TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Equivariance
variable {k B G : Type*} [Field k] [Category* B] [BraidedFusionCategory k B]
  [IsAlgClosed k] [CharZero k] [Group G] (ρ : G →* BraidedAutEquivClass k B)
  (nd : IsMugerNondegenerate B)

/-- Monodromy intertwines the action on invertible objects and conjugation
on monoidal automorphisms of the identity. -/
theorem monodromy_equivariant (g : G) (x : (Skeleton B)ˣ) :
    monodromyEquiv k nd (invertibleCoefficients ρ g x) =
      coefficients ρ g (monodromyEquiv k nd x) := by
  let R := representatives ρ
  rw [R.invertibleCoefficients_apply]
  change _ = coefficientAction k B (ρ g) _
  rw [← R.represents g]
  exact (monodromyEquiv_natural k nd nd (R.T g).equiv x).symm

/-- Inverse monodromy is equivariant for the same two actions. -/
theorem inverseMonodromy_equivariant (g : G) (s : TensorIdentityAut B) :
    (monodromyEquiv k nd).symm (coefficients ρ g s) =
      invertibleCoefficients ρ g ((monodromyEquiv k nd).symm s) := by
  apply (monodromyEquiv k nd).injective
  rw [monodromy_equivariant, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Equivariance

universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type (max u v)} [Category.{v} B] [BraidedFusionCategory k B]
  {G : Type (max u v)} [Group G] (ρ : G →* BraidedAutEquivClass k B)
  (nd : IsMugerNondegenerate B)

/-- The coefficient isomorphism `Hⁿ(G, Aut⊗(𝟭 B)) ≃+ Hⁿ(G, Inv(B))`
induced by inverse monodromy. -/
def invertibleCohomology (n : ℕ) :
    groupCohomology (twistedCoefficients (coefficients ρ)) n ≃+
      groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) n :=
  CoefficientTransport.cohomology (monodromyEquiv k nd).symm
    (inverseMonodromy_equivariant ρ nd) n

/-- The obstruction to lifting `ρ` to a categorical action, in `H³(G, Inv(B))`. -/
def invertibleObstruction₃ :
    groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 3 :=
  invertibleCohomology ρ nd 3 (obstruction₃ ρ)

/-- Vanishing agrees with the intrinsic obstruction of the categorical group. -/
theorem invertibleObstruction₃_eq_zero_iff :
    invertibleObstruction₃ ρ nd = 0 ↔ obstruction₃ ρ = 0 :=
  (invertibleCohomology ρ nd 3).map_eq_zero_iff

/-- `O₃(ρ) = 0` exactly when the outer action lifts to a linear braided
categorical group action with the prescribed isomorphism classes. -/
theorem invertibleObstruction₃_eq_zero_iff_lift :
    invertibleObstruction₃ ρ nd = 0 ↔ Nonempty (Lift ρ) :=
  (invertibleObstruction₃_eq_zero_iff ρ nd).trans (obstruction₃_eq_zero_iff_lift ρ)

variable {ρ}

/-- For any representative functors and multiplication maps, inverse
monodromy takes their defect to a twisted three-cocycle of invertible classes. -/
theorem Representatives.Comparisons.invertibleDefect_cocycle
    {R : Representatives ρ} (m : R.Comparisons) :
    IsTwistedThreeCocycle (invertibleCoefficients ρ)
      (fun a b c => (monodromyEquiv k nd).symm (m.defect a b c)) :=
  CoefficientTransport.three _ (inverseMonodromy_equivariant ρ nd) m.defect_cocycle

/-- The invertible-object obstruction is the class of this three-cocycle,
independently of the choices of representatives and comparisons. -/
theorem invertibleObstruction₃_eq {R : Representatives ρ} (m : R.Comparisons) :
    invertibleObstruction₃ ρ nd = (m.invertibleDefect_cocycle nd).cohomologyClass := by
  rw [invertibleObstruction₃, obstruction₃_eq m]
  exact CoefficientTransport.cohomology_three _ (inverseMonodromy_equivariant ρ nd)
    m.defect_cocycle

end CatLib.BraidedAutEquivClass
