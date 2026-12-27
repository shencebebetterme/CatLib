/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:35 +08:00
-/
import CatLib.GroupTheory.CircleCohomology

/-! Circle coefficients in the associator and pentagon obstruction degrees. -/

open CategoryTheory CatLib
universe u
variable (G : Type u) [Group G] [Finite G]
noncomputable section

example :
    groupCohomology (trivialAssociatorCoefficients G (ULift.{u} Circle)) 3 ≅
      groupCohomology (trivialAssociatorCoefficients G (ULift.{u} ℂˣ)) 3 :=
  CircleCohomology.iso G 2

example : (CircleCohomology.iso G 3).hom =
    (groupCohomology.functor (ULift.{u} ℤ) G 4).map (CircleCohomology.inclusion G) := rfl

example {k : Type u} [CommRing k] (A : Rep k G) :
    Nat.card G • 𝟙 (groupCohomology A 3) = 0 := cohomologyCard_smul_id A 2
