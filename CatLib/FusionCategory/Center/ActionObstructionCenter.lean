/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:16:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.ActionObstructionClasses
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # The third obstruction for actions on a Drinfeld center

Given a fusion category `C` over an algebraically closed field of
characteristic zero and `ρ : G → Autᵇʳ(Z(C))`, the class
`O₃(ρ) ∈ H³(G, Inv(Z(C)))` obstructs lifting the outer action to
a braided categorical action. No spherical or braided structure on `C`
is required. After vanishing, the multiplication choices for any fixed
representatives form a torsor under `H²(G, Inv(Z(C)))`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [FusionCategory k C] {G : Type (max u v)} [Group G]
attribute [local instance] FusionCategory.center
/-- The inherited braiding on the fusion center, used for monodromy coefficients. -/
local instance actionCenterFusion : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k (Center C)

variable (ρ : G →* BraidedAutEquivClass k (Center C))

/-- The obstruction in `H³(G, Inv(Z(C)))` for the action `g · [X] = [T_g(X)]`. -/
def obstruction₃ :
    groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 3 :=
  invertibleObstruction₃ ρ (isMugerNondegenerate_center k)

/-- The obstruction vanishes if and only if there is a braided categorical
action on the Drinfeld center representing `ρ`. -/
theorem obstruction₃_eq_zero_iff_lift : obstruction₃ ρ = 0 ↔ Nonempty (Lift ρ) :=
  invertibleObstruction₃_eq_zero_iff_lift ρ (isMugerNondegenerate_center k)

variable {ρ}

/-- On any chosen representatives of the outer action one obtains the same
obstruction as the class of the inverse-monodromy image of the defect. -/
theorem obstruction₃_eq {R : Representatives ρ} (m : R.Comparisons) :
    obstruction₃ ρ = (m.invertibleDefect_cocycle (isMugerNondegenerate_center k)).cohomologyClass :=
  invertibleObstruction₃_eq _ m

/-- If the obstruction vanishes, the isomorphism classes of coherent
comparison systems are parametrized by `H²(G, Inv(Z(C)))` after a choice of origin. -/
theorem classification_of_vanishing (R : Representatives ρ) (h : obstruction₃ ρ = 0) :
    Nonempty (Quotient (Representatives.Coherent.isomorphism R) ≃
      groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :=
  R.invertibleClassification_of_vanishing (isMugerNondegenerate_center k) h

/-- A base system `m` exhibits the torsor of lifts on `R` under the second
cohomology of the invertible objects of the center. -/
@[instance_reducible] def actionTorsor {R : Representatives ρ} (m : R.Coherent) :
    AddTorsor (groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2)
      (Quotient (Representatives.Coherent.isomorphism R)) :=
  m.invertibleTorsor (isMugerNondegenerate_center k)

end CatLib.FusionCenter
