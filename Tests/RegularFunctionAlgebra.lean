/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:31:10 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra

/-! # The regular algebra and its torsor map in finite representations

Separability and the isomorphism `A ⊗ A ≅ ⨁ g : G, A` require no
characteristic hypothesis. Splitting the unit uses `|G| ≠ 0` in `k`.
-/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable (k G : Type u) [Field k] [Group G] [Fintype G]

example : IsCommMonObj (functionAlgebra k G).X := inferInstance
example : IsSeparableAlgebraObject (functionAlgebra k G).X := functionAlgebra_separable k G
example [NeZero (Nat.card G : k)] :
    IsSplitMono (MonObj.one (X := (functionAlgebra k G).X)) := inferInstance

example :
    let A := (functionAlgebra k G).X
    IsIso (biproduct.lift (f := fun _ : G => A)
      (fun g => A ◁ (rightTranslation k G g).asHom.hom ≫ MonObj.mul (X := A))) :=
  functionAlgebra_galois k G

#print axioms functionAlgebra_splitUnit
#print axioms functionAlgebra_separable
#print axioms functionAlgebra_galois
