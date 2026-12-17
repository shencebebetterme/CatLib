/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:57:46 +08:00
-/
import CatLib.TensorCategory.Module.DualCokernel

/-! Evaluate twice with independent universes. No abelian structure on
the double-dual category is required for this cokernel criterion. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open CatLib CatLib.DualModuleCategory
universe u v w z

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M : Type w} [Category.{z} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

local notation "D" => DualModuleCategory C M k
local notation "DD" => DualModuleCategory (DualModuleCategory C M k) M k

example (m : M) : (actionRight DD m).Additive := inferInstance
example (m : M) : (actionRight DD m).Linear k := inferInstance

example {X Y Z : DD} {f : X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0)
    (hp : ∀ m : M, IsColimit ((CokernelCofork.ofπ g w).map (actionRight DD m))) :
    IsColimit (CokernelCofork.ofπ g w) :=
  isColimitOfPointwise w hp

example {Y Z : D} (g : Y ⟶ Z) (h : ∀ m : M, Epi ((actionRight D m).map g)) : Epi g :=
  epiOfPointwise g h

section
variable {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [∀ c : C, (actionLeft N c).Additive]

example {X Y Z : RightExactModuleFunctor C M N k} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0)
    (hp : ∀ m : M, IsColimit
      ((CokernelCofork.ofπ g w).map (RightExactModuleFunctor.evaluation k C N m))) :
    IsColimit (CokernelCofork.ofπ g w) :=
  RightExactModuleFunctor.isColimitOfPointwise w hp

end

#print axioms RightExactModuleFunctor.evaluation_additive
#print axioms RightExactModuleFunctor.evaluation_linear
#print axioms RightExactModuleFunctor.epiOfPointwise
#print axioms RightExactModuleFunctor.isColimitOfPointwise
#print axioms actionRight_additive
#print axioms actionRight_linear
#print axioms epiOfPointwise
#print axioms isColimitOfPointwise
