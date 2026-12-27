/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:38:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedComponent
public import CatLib.FusionCategory.Grading.PicardTwistProduct
public import CatLib.FusionCategory.Grading.CrossedLift
public import CatLib.CategoryTheory.Monoidal.HalfBraidingSquare

/-! # From twisted charges to crossings in a graded extension

On a component of degree `g`, cancel the ordinary neutral half-braiding
from the comparison of two left actions. This produces the crossing
between the component and the marked neutral subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction CategoricalGroupAction
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction Classical
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

section
variable {D : Type*} [Category* D] [MonoidalCategory D] {X Y U V W m : D}

/-- Commuting a neutral object past a changed charge gives the tensor equation. -/
theorem tensor_of_charge (y : HalfBraiding Y) (a : X ⊗ m ≅ m ⊗ X)
    (z : (X ⊗ Y) ⊗ m ≅ m ⊗ (X ⊗ Y))
    (q : m ⊗ X ⟶ U ⊗ m) (r : m ⊗ Y ⟶ V ⊗ m) (p : m ⊗ (X ⊗ Y) ⟶ W ⊗ m)
    (f : U ⊗ V ⟶ W)
    (u : (α_ Y X m).inv ≫ (y.β X).hom ▷ m ≫ z.hom ≫ (α_ m X Y).inv =
      Y ◁ a.hom ≫ (y.β (m ⊗ X)).hom)
    (v : z.hom ≫ p = (y.β X).inv ▷ m ≫ (α_ Y X m).hom ≫
      Y ◁ (a.hom ≫ q) ≫ ((α_ Y U m).inv ≫ (y.β U).hom ▷ m ≫ (α_ U Y m).hom) ≫
      U ◁ ((y.β m).hom ≫ r) ≫ (α_ U V m).inv ≫ f ▷ m) :
    (α_ m X Y).hom ≫ p = q ▷ Y ≫ (α_ U m Y).hom ≫ U ◁ r ≫ (α_ U V m).inv ≫ f ▷ m := by
  apply (cancel_epi (α_ m X Y).inv).mp
  apply (cancel_epi z.hom).mp
  apply (cancel_epi ((y.β X).hom ▷ m)).mp
  apply (cancel_epi (α_ Y X m).inv).mp
  rw [Iso.inv_hom_id_assoc, v, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight,Category.id_comp,Iso.inv_hom_id_assoc,reassoc_of% u,
    ← y.naturality_assoc, y.monoidal U m]
  simp only [whiskerLeft_comp,Category.assoc,Iso.inv_hom_id_assoc]
end

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ)

local notation "C" => γ.Component 1

include B in
theorem neutral_tensor_charge (X Y : C) (m : D) :
    (α_ Y.obj X.obj m).inv ≫ (B.neutralIso Y.property X.obj).hom ▷ m ≫
      (B.neutralIso (X ⊗ Y).property m).hom ≫ (α_ m X.obj Y.obj).inv =
    Y.obj ◁ (B.neutralIso X.property m).hom ≫ (B.neutralIso Y.property (m ⊗ X.obj)).hom := by
  rw [B.neutralIso_left_assoc (Y ⊗ X).property]
  have w := B.neutralIso_reverse Y.property X.property m
  have t := B.neutralIso_forward Y.property m X.obj
  rw [← cancel_mono (α_ m X.obj Y.obj).hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (cancel_epi (α_ Y.obj X.obj m).hom).mp
  rw [Iso.hom_inv_id_assoc]
  have v := congrArg (fun f => (α_ Y.obj X.obj m).hom ≫ f ≫ (α_ m Y.obj X.obj).hom) w
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc] at v
  erw [v]
  simp only [Category.assoc]
  rw [← t,Iso.inv_hom_id_assoc]

end CatLib.CrossedBraiding
