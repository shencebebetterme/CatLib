/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:34:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockAbelian
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # A rectangular block as a module over its left diagonal -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

variable [Simple U]
attribute [local instance] blockFusion

/-- Left translation in a rectangular block. The tensor product and
associator are ambient, and the unit constraint is restricted to U. -/
@[instance_reducible] def action : MonoidalLeftAction B M where
  actionObj := blockTensor u v
  actionHomLeft f m := (P).homMk (f.hom ▷ m.obj)
  actionHomRight X {_ _} g := (P).homMk (X.obj ◁ g.hom)
  actionHom f g := (P).homMk (f.hom ⊗ₘ g.hom)
  actionAssocIso X Y m := (P).isoMk (α_ X.obj Y.obj m.obj)
  actionUnitIso m := (P).isoMk (rowIso u v m)
  actionHom_def f g := (P).hom_ext (tensorHom_def f.hom g.hom)
  actionHomRight_id X m := (P).hom_ext (whiskerLeft_id X.obj m.obj)
  id_actionHomLeft X m := (P).hom_ext (id_whiskerRight X.obj m.obj)
  actionHom_comp f g h k := (P).hom_ext
    (tensorHom_comp_tensorHom f.hom h.hom g.hom k.hom).symm
  actionAssocIso_hom_naturality f g h :=
    (P).hom_ext (associator_naturality f.hom g.hom h.hom)
  actionUnitIso_hom_naturality {m n} f := by
    apply (P).hom_ext
    change (u.i ▷ m.obj ≫ (λ_ m.obj).hom) ≫ f.hom =
      U ◁ f.hom ≫ u.i ▷ n.obj ≫ (λ_ n.obj).hom
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  whiskerLeft_actionHomLeft X {_ _} f m := (P).hom_ext (whisker_assoc X.obj f.hom m.obj)
  whiskerRight_actionHomLeft X f m := (P).hom_ext (whiskerRight_tensor_symm f.hom X.obj m.obj)
  associator_actionHom X Y Z m := (P).hom_ext (pentagon X.obj Y.obj Z.obj m.obj)
  leftUnitor_actionHom X m := by
    apply (P).hom_ext
    change (u.i ▷ X.obj ≫ (λ_ X.obj).hom) ▷ m.obj =
      (α_ U X.obj m.obj).hom ≫ u.i ▷ (X.obj ⊗ m.obj) ≫ (λ_ (X.obj ⊗ m.obj)).hom
    rw [comp_whiskerRight, whiskerRight_tensor, leftUnitor_tensor_hom]
    simp
  rightUnitor_actionHom X m := by
    apply (P).hom_ext
    change (X.obj ◁ u.i ≫ (ρ_ X.obj).hom) ▷ m.obj =
      (α_ X.obj U m.obj).hom ≫ X.obj ◁ (u.i ▷ m.obj ≫ (λ_ m.obj).hom)
    rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

attribute [local instance] action

theorem linear : LinearModuleCategory B M ℂ := by
  let (X : B) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) X
  let (m : M) : (actionRight B m).Additive := {
    map_add := fun {_ _ f g} => (P).hom_ext
      (MonoidalPreadditive.add_whiskerRight f.hom g.hom) }
  exact {
    toLocallyFinite := SerreSubcategory.locallyFinite (P) ℂ
    additive_left := fun X => {
      map_add := fun {_ _ f g} => (P).hom_ext
        (MonoidalPreadditive.whiskerLeft_add f.hom g.hom) }
    linear_left := fun X => {
      map_smul := fun f r => (P).hom_ext (MonoidalLinear.whiskerLeft_smul X.obj r f.hom) }
    linear_right := fun m => {
      map_smul := fun f r => (P).hom_ext (MonoidalLinear.smul_whiskerRight r f.hom m.obj) }
    leftExact_right := fun m => (exact_of_all_projective (actionRight B m)).1
    rightExact_right := fun m => (exact_of_all_projective (actionRight B m)).2 }

theorem exact_action : IsExactModuleAction B M :=
  fun _ _ _ => projective_of_semisimple (semisimple u v) _

end CatLib.Frobenius.LocalBlock
