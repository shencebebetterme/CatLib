/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:06:54 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExteriorCoherence

/-! # The regular action on the first tensor factor of a pure pair -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M : Type*} {N : Type (max (v+1) l)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
local notation "J" => T.tensor.obj
local notation "U" => 𝟙_ C

local notation "R" => act T

instance act_monoidal : (R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := unit T
    μIso := mul T
    μIso_hom_natural_left := fun f Z => natural_left T f Z
    μIso_hom_natural_right := fun X f => natural_right T X f
    associativity := by
      intro X Y Z
      refine (pentagon T X Y Z).trans ?_
      ext n
      exact (Category.id_comp _).symm
    left_unitality := fun X => (left_unit T X).symm
    right_unitality := fun X => (right_unit T X).symm }

open MonoidalOpposite

/-- Extend the regular right action of C across the Deligne product. -/
@[instance_reducible] def rightAction : MonoidalLeftAction Cᴹᵒᵖ N :=
  actionOfMonoidalFunctorToEndofunctorMop (reversedFunctor (act T))

theorem linear : letI := rightAction T
    ∀ X : Cᴹᵒᵖ, (actionLeft N X).Linear k :=
  fun X => (rex T X.unmop).2

def sliceComp (X : C) (m : M) :
    ((R).obj X).obj ((slice T).obj m) ≅ (J).obj (X,m) :=
  comp T (U) X m ≪≫ (J).mapIso ((λ_ X).prod (Iso.refl m))

def sliceIso : letI := rightAction T
    regularSlice T ≅ Functor.curry.obj (J) := by
  letI := rightAction T
  refine NatIso.ofComponents (fun X => NatIso.ofComponents (sliceComp T X) ?_) ?_
  · rename_i X
    intro m n f
    change ((R).obj X).map ((J).map (𝟙 (U) ×ₘ f)) ≫ (sliceComp T X n).hom =
      (sliceComp T X m).hom ≫ (J).map (𝟙 X ×ₘ f)
    simp only [sliceComp,Iso.trans_hom,Category.assoc,comp_map_assoc,
      CategoryTheory.Functor.mapIso_hom,← (J).map_comp]
    congr 2
    ext <;> simp
  · intro X Y f
    ext m
    change ((R).map f).app ((J).obj (U,m)) ≫ (sliceComp T Y m).hom =
      (sliceComp T X m).hom ≫ (J).map (f ×ₘ 𝟙 m)
    simp only [sliceComp,Iso.trans_hom,Category.assoc,comp_param_assoc,
      CategoryTheory.Functor.mapIso_hom,← (J).map_comp]
    congr 2
    ext <;> simp

end CatLib.RelativeSequence.ExteriorRight
