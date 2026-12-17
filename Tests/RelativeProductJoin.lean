/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:49:46 +08:00
-/
import CatLib.FusionCategory.SuperWitt.RelativeProduct

/-! Client checks for multiplication as a relative Deligne product. -/

open CategoryTheory MonoidalCategory CatLib
noncomputable section
universe v u w

section Join
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

example : RelativeDeligneTensorProduct.{v,u} (C := (S ⊓ T).Category)
    (M := S.Category) (N := T.Category) (P := (S ⊔ T).Category) k :=
  S.relativeProduct T

example (D : Type u) [Category.{v} D] [Abelian D] [Linear k D] :
    (relativeDeligneRestriction D k (S.relativeProduct.{v,u} T).tensor).IsEquivalence :=
  (S.relativeProduct T).universal D

example (m : S.Category) (n : T.Category) :
    ((S.relativeProduct.{v,u} T).tensor.obj.toFunctor.obj (m,n)).obj = m.obj ⊗ n.obj :=
  S.relativeProduct_obj.{v,u} T m n

end Join

section SuperWitt
open CatLib.SuperWitt
attribute [local instance] productBraiding
variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k] {X Y Z : Model k}
  (p : Product X Y Z) [Fintype (SimpleClass Z.C)]

example : LinearBraidedEquivalence k (SVec k) (p.L ⊓ p.R).Category :=
  p.baseEquivalence

example : RelativeDeligneTensorProduct.{v,u} (C := (p.L ⊓ p.R).Category)
    (M := p.L.Category) (N := p.R.Category) (P := Z.C) k :=
  p.relativeProduct

example : p.relativeProduct.{w,v,u}.tensor.obj.toFunctor.Braided :=
  p.relativeProductBraided.{w,v,u}

example : p.leftEquivalence.equiv.functor.prod p.rightEquivalence.equiv.functor ⋙
    p.relativeProduct.{w,v,u}.tensor.obj.toFunctor = p.exterior.obj :=
  p.relativeProduct_exterior.{w,v,u}
end SuperWitt

#print axioms ClosedSimpleClasses.projection_tensor_right
#print axioms ClosedSimpleClasses.property_sup_iff_retract
#print axioms ClosedSimpleClasses.Intersection.map_contract
#print axioms ClosedSimpleClasses.Intersection.pairMaps
#print axioms ClosedSimpleClasses.relativeProductOfDense
#print axioms ClosedSimpleClasses.relativeProduct
#print axioms RelativeDeligneTensorProduct.ofTargetEquivalence
#print axioms SuperWitt.Product.baseEquivalence
#print axioms SuperWitt.Product.relativeProduct
#print axioms SuperWitt.Product.relativeProductBraided
#print axioms SuperWitt.Product.relativeProduct_exterior
