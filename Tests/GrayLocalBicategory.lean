/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:06:28 +08:00
-/
import CatLib.TwoCategory.Local.Gray.Bicategory

/-! Checks on the two strict module bicategories and the two forgetful 2-functors. -/

namespace CatLib.TwoCategory.Gray.Algebra.Tests
open CategoryTheory Bicategory RightModule

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {A : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}
    {M N P : LocalModule k}

example : Strict S.Module := inferInstance

example : Strict (LocalModule k) := inferInstance

example (F : M ⟶ N) (H : N ⟶ P) : (F ≫ H).obj.hom = F.obj.hom ≫ H.obj.hom := rfl

example (F : M ⟶ N) (H : N ⟶ P) : (F ≫ H).obj.act.symm = F.obj.compSquare H.obj := rfl

example (F : M ⟶ N) (H : N ⟶ P) : M.holonomy.Compatible P.holonomy (F.obj ≫ H.obj) :=
  (F ≫ H).property

example (F : M ⟶ N) {H K : N ⟶ P} (u : H ⟶ K) :
    (F ◁ u).hom.cell = F.obj.hom ◁ u.hom.cell := rfl

example {F H : M ⟶ N} (u : F ⟶ H) (K : N ⟶ P) :
    (u ▷ K).hom.cell = u.hom.cell ▷ K.obj.hom := rfl

example : ((LocalModule.forget k).mapFunctor M N).FullyFaithful :=
  LocalModule.forgetFullyFaithful M N

example (X Y : S.Module) : ((Module.forget S).mapFunctor X Y).Faithful := inferInstance

#print axioms Square.push_stack
#print axioms Square.slot₁_push
#print axioms Square.slot₂_stack
#print axioms RightPasting.acrossLast_stack
#print axioms RightPasting.acrossUnit_stack
#print axioms Map.assoc_comp
#print axioms Map.unit_comp
#print axioms Map.comp
#print axioms Holonomy.comp
#print axioms Cell.associator
#print axioms Module.bicategory
#print axioms Module.strict
#print axioms Module.forget
#print axioms LocalModule.bicategory
#print axioms LocalModule.strict
#print axioms LocalModule.forget
#print axioms LocalModule.forgetFullyFaithful

end CatLib.TwoCategory.Gray.Algebra.Tests
