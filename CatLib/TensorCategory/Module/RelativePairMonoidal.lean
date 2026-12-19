/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:37:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneWhiskering
public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.TensorCategory.Module.DoubleDualAction

/-! # Monoidal actions of pairs on a relative Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v u
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction endofunctorMonoidalCategory
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)

local notation "S" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => RightExactModuleFunctor C N N k
local notation "J" => T.tensor.obj.toFunctor

/-- A pair of commuting endofunctors acts on the relative Deligne product.
The tensor convention in this statement is diagrammatic composition. -/
instance pairProduct_monoidal : (T.pairProduct T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := T.mapIdentity.symm
    μIso := T.pairTensor T T
    μIso_hom_natural_left := fun f Y => T.pairTensor_left T T f Y
    μIso_hom_natural_right := fun X f => T.pairTensor_right T T X f
    associativity := T.pairTensor_assoc T T T
    left_unitality := T.pairTensor_unit_left T
    right_unitality := T.pairTensor_unit_right T }

abbrev firstEnd : S ⥤ P ⥤ P := Prod.sectL (S) (𝟙_ (R)) ⋙ T.pairProduct T

abbrev secondEnd : R ⥤ P ⥤ P := Prod.sectR (𝟙_ (S)) (R) ⋙ T.pairProduct T

def firstIso (F : S) (m : M) (n : N) :
    ((T.firstEnd.obj F).obj ((J).obj (m,n))) ≅ (J).obj (F.obj.toFunctor.obj m,n) :=
  T.pairIso T (F,𝟙_ (R)) m n

def secondIso (F : R) (m : M) (n : N) :
    ((T.secondEnd.obj F).obj ((J).obj (m,n))) ≅ (J).obj (m,F.obj.toFunctor.obj n) :=
  T.pairIso T (𝟙_ (S),F) m n

end CatLib.RelativeDeligneTensorProduct
