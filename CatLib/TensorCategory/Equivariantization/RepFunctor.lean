/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:44:34 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepObject
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-!
# The canonical functor from representations to the center

For a linear action, the assignment `V ↦ V ⊙ 𝟙` is functorial. Its columns
are central relative to the forgetful functor `Cᴳ ⥤ C` even though single
columns need not be equivariant.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RegularRep
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] (C : Type*) [Category* C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    [CategoricalGroupAction G C]

local notation "E" => EquivariantObject G C
local notation "U" => (𝟙_ C)
local notation "I" => (𝟙_ E)
local notation "P" V => FiniteCopower.obj k V (𝟙_ C)
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)


variable {V W : FDRep k G}

/-- Apply the intertwiner to the vector coordinate. -/
def onMap (f : V ⟶ W) : (P V) ⟶ (P W) :=
  FiniteCopower.desc k ((j W).comp f.hom.hom.hom)

omit [CategoricalGroupAction G C] in
@[reassoc] theorem ι_onMap (f : V ⟶ W) (v : V) :
    (j V) v ≫ onMap C f = (j W) (f.hom.hom.hom v) :=
  FiniteCopower.ι_desc k _ v

variable [MonoidalGroupAction G C] [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k]

theorem onMap_fixed (f : V ⟶ W) (g : G) :
    translate g (object C V) (object C W) (onMap C f) = onMap C f := by
  apply FiniteCopower.hom_ext k
  intro v
  obtain ⟨w, rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
  rw [← translate_ι C V g, ← translate_comp g (I) (object C V) (object C W),
    ι_onMap, translate_ι, translate_ι, ι_onMap]
  exact congrArg (j W) (DFunLike.congr_fun (congrArg (fun a => a.hom.hom) (f.comm g)) w).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An intertwining map preserves the central crossing. -/
def map (f : V ⟶ W) : central C V ⟶ central C W where
  f := ⟨onMap C f, fun g => (invariant_iff g _ _ _).mp (onMap_fixed C f g)⟩
  comm X := by
    apply Hom.ext
    change (onMap C f ⊗ₘ 𝟙 X.obj) ≫ (crossing C W X).hom.hom =
      (crossing C V X).hom.hom ≫ (𝟙 X.obj ⊗ₘ onMap C f)
    erw [tensorHom_id, id_tensorHom]
    apply FiniteCopower.hom_ext_right k V (U) X.obj
    intro v
    erw [← comp_whiskerRight_assoc, ι_onMap, ι_crossing, ι_crossing_assoc,
      ← whiskerLeft_comp, ι_onMap]

variable (k G) in
/-- The canonical representation functor `Repₖ(G) ⥤ Z(Cᴳ)`. -/
def functor : FDRep k G ⥤ Center (E) where
  obj := central C
  map := map C
  map_id V := by
    apply Center.ext
    apply Hom.ext
    change onMap C (𝟙 V) = 𝟙 (P V)
    apply FiniteCopower.hom_ext k
    intro v
    rw [ι_onMap, Category.comp_id]
    rfl
  map_comp {V W Z} f g := by
    apply Center.ext
    apply Hom.ext
    change onMap C (f ≫ g) = onMap C f ≫ onMap C g
    apply FiniteCopower.hom_ext k
    intro v
    rw [ι_onMap, ι_onMap_assoc, ι_onMap]
    rfl

/-- Each column is a map in the center relative to `Cᴳ ⥤ C`. -/
def column (V : FDRep k G) (v : V) :
    𝟙_ (RelativeCenter (forget G C)) ⟶
      (RelativeCenter.push (forget G C)).obj (central C V) where
  f := (j V) v
  comm X := by
    change (j V) v ▷ X.obj ≫ (𝟙 _ ≫ (crossing C V X).hom.hom ≫ 𝟙 _) =
      ((λ_ X.obj).hom ≫ (ρ_ X.obj).inv) ≫ X.obj ◁ (j V) v
    erw [Category.id_comp, Category.comp_id, ι_crossing, Category.assoc]


end CatLib.EquivariantObject.RegularRep
