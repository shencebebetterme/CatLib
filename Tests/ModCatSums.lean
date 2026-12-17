/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:04:51 +08:00
-/
import CatLib.TwoCategory.Modules.Sums

/-! Componentwise action, ordinary sum and adjoint legs. -/

namespace ModCatSumsTests
open CategoryTheory CatLib CatLib.TwoCategory
open CategoryTheory.MonoidalCategory
open scoped MonoidalLeftAction
noncomputable section
universe u t

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type t} [Category.{u} C] [MultifusionCategory k C]
  {n : ℕ} (D : Fin n → ModCat.{u,u+1} k C)

example : HasFiniteSums (ModCat.{u,u+1} k C) := ModCat.hasFiniteSums
example : (ModCat.sum D).toTwoVect = TwoVect.sum (ModCat.spaces D) := rfl
example (X : C) (m : ModCat.sum D) (i : Fin n) : (X ⊙ₗ m) i = X ⊙ₗ m i := rfl
example (i : Fin n) :
    Bicategory.Adjunction ((ModCat.directSum D).ι₀ i) ((ModCat.directSum D).π i) :=
  ModCat.inclusionAdjunction D i

#print axioms ModCat.tupleAction
#print axioms ModCat.sum
#print axioms ModCat.tupleProjection
#print axioms ModCat.productCone
#print axioms ModCat.inclusionAdjunction
#print axioms ModCat.inclusionProjection
#print axioms ModCat.offDiagonal
#print axioms ModCat.directSum
#print axioms ModCat.hasFiniteSums

end
end ModCatSumsTests
