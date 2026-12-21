/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:55:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fusion

/-! # Reversing a bimonad

Keep the underlying category and monad unchanged, so that equalizers and
their preservation are literally the original ones. Only tensor order and
the two inputs of the opmonoidal comparison change.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [MonoidalCategory C]

@[instance_reducible] def tensorReversal : MonoidalCategory C where
  tensorObj X Y := Y ⊗ X
  tensorUnit := 𝟙_ C
  tensorHom f g := g ⊗ₘ f
  whiskerLeft X _ _ g := g ▷ X
  whiskerRight f Y := Y ◁ f
  associator X Y Z := (α_ Z Y X).symm
  leftUnitor X := ρ_ X
  rightUnitor X := λ_ X
  tensorHom_def f g := tensorHom_def' g f
  id_tensorHom_id X Y := id_tensorHom_id Y X
  tensorHom_comp_tensorHom f g h i := tensorHom_comp_tensorHom g f i h
  whiskerLeft_id X Y := id_whiskerRight Y X
  id_whiskerRight X Y := whiskerLeft_id Y X
  associator_naturality f g h := associator_inv_naturality h g f
  leftUnitor_naturality f := rightUnitor_naturality f
  rightUnitor_naturality f := leftUnitor_naturality f
  pentagon _ _ _ _ := pentagon_inv
  triangle X Y := triangle_assoc_comp_right Y X

variable {C} {D : Type*} [Category* D] [MonoidalCategory D]
open Functor.OplaxMonoidal

@[instance_reducible] def reverseOplax (F : C ⥤ D) [F.OplaxMonoidal] :
    letI := tensorReversal C
    letI := tensorReversal D
    F.OplaxMonoidal :=
  @Functor.OplaxMonoidal.mk C _ (tensorReversal C) D _ (tensorReversal D) F
    (η F) (fun X Y => δ F Y X) (fun f Z => δ_natural_right F Z f)
    (fun Z f => δ_natural_left F f Z) (fun X Y Z => associativity_inv F Z Y X)
    (right_unitality F) (left_unitality F)

namespace Bimonad
variable (T : Monad C) [IsBimonad T]

@[instance_reducible] def cop : @IsBimonad C _ (tensorReversal C) T :=
  @IsBimonad.mk C _ (tensorReversal C) T (reverseOplax T.toFunctor)
    (fun X Y => IsBimonad.unit_tensor (T := T) Y X) (IsBimonad.unit_one (T := T))
    (fun X Y => IsBimonad.mul_tensor (T := T) Y X) (IsBimonad.mul_one (T := T))

theorem cop_right (X Y : C) :
    @rightFusion C _ (tensorReversal C) T (cop T) X Y = leftFusion T Y X := rfl

theorem cop_left (X Y : C) :
    @leftFusion C _ (tensorReversal C) T (cop T) X Y = rightFusion T Y X := rfl

end Bimonad
end CatLib
