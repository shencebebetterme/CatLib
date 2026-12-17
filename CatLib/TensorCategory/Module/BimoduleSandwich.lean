/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:05:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.SandwichLineator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The simultaneous action of a pair on a regular bimodule functor

The composite of the two lineators through `(X ⊗ m) ⊗ Y` is coherent.
The middle step of its associativity proof is precisely the bimodule
functor interchange. No strictness is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {F : C ⥤ C}
local notation "A" => C × Cᴹᵒᵖ

namespace SandwichLineator
variable (B : BimoduleFunctor C C C C)
local notation "G" => B.toFunctor

abbrev leftMap (X m : C) : X ⊗ (G).obj m ⟶ (G).obj (X ⊗ m) := μₗ (G) X m
abbrev rightMap (Y m : C) : (G).obj m ⊗ Y ⟶ (G).obj (m ⊗ Y) := μₗ (G) (mop Y) m
local notation "L" => leftMap B
local notation "R" => rightMap B

@[reassoc] theorem left_natural (X : C) {m n : C} (f : m ⟶ n) :
    X ◁ (G).map f ≫ L X n = L X m ≫ (G).map (X ◁ f) :=
  μₗ_naturality_right (G) X f

@[reassoc] theorem right_natural (Y : C) {m n : C} (f : m ⟶ n) :
    (G).map f ▷ Y ≫ R Y n = R Y m ≫ (G).map (f ▷ Y) :=
  μₗ_naturality_right (G) (mop Y) f

@[reassoc] theorem left_map {X Y : C} (f : X ⟶ Y) (m : C) :
    f ▷ (G).obj m ≫ L Y m = L X m ≫ (G).map (f ▷ m) :=
  μₗ_naturality_left (G) f m

@[reassoc] theorem right_map {X Y : C} (f : X ⟶ Y) (m : C) :
    (G).obj m ◁ f ≫ R Y m = R X m ≫ (G).map (m ◁ f) :=
  μₗ_naturality_left (G) f.mop m

@[reassoc] theorem left_tensor (X Y m : C) :
    L (X ⊗ Y) m ≫ (G).map (α_ X Y m).hom =
      (α_ X Y ((G).obj m)).hom ≫ X ◁ L Y m ≫ L X (Y ⊗ m) :=
  μₗ_associativity (G) X Y m

@[reassoc] theorem right_tensor (Y Z m : C) :
    R (Z ⊗ Y) m ≫ (G).map (α_ m Z Y).inv =
      (α_ ((G).obj m) Z Y).inv ≫ R Z m ▷ Y ≫ R Y (m ⊗ Z) :=
  μₗ_associativity (G) (mop Y) (mop Z) m

theorem commute (X Y m : C) :
    L X m ▷ Y ≫ R Y (X ⊗ m) ≫ (G).map (α_ X m Y).hom =
      (α_ X ((G).obj m) Y).hom ≫ X ◁ R Y m ≫ L X (m ⊗ Y) := by
  have h : (α_ X ((G).obj m) Y).inv ≫ L X m ▷ Y ≫ R Y (X ⊗ m) =
      X ◁ R Y m ≫ L X (m ⊗ Y) ≫ (G).map (α_ X m Y).inv := B.interchange X m Y
  simpa using (α_ X ((G).obj m) Y).hom ≫= h =≫ (G).map (α_ X m Y).hom

/-- Move the functor past the two left factors and then the inner right factor. -/
theorem inner (X Y Z m : C) :
    L (X ⊗ Y) m ▷ Z ≫ R Z ((X ⊗ Y) ⊗ m) ≫ (G).map ((α_ X Y m).hom ▷ Z) ≫
      (G).map (α_ X (Y ⊗ m) Z).hom =
    (α_ X Y ((G).obj m)).hom ▷ Z ≫ (α_ X (Y ⊗ (G).obj m) Z).hom ≫
      X ◁ (L Y m ▷ Z ≫ R Z (Y ⊗ m)) ≫ L X ((Y ⊗ m) ⊗ Z) := by
  rw [← right_natural_assoc, ← comp_whiskerRight_assoc, left_tensor,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    commute, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

theorem outer (X Y Z W m : C) :
    L (X ⊗ Y) m ▷ (Z ⊗ W) ≫ R (Z ⊗ W) ((X ⊗ Y) ⊗ m) ≫
      (G).map (α_ ((X ⊗ Y) ⊗ m) Z W).inv ≫
      (G).map ((α_ X Y m).hom ▷ Z ▷ W) ≫ (G).map ((α_ X (Y ⊗ m) Z).hom ▷ W) =
    (α_ ((X ⊗ Y) ⊗ (G).obj m) Z W).inv ≫ (α_ X Y ((G).obj m)).hom ▷ Z ▷ W ≫
      (α_ X (Y ⊗ (G).obj m) Z).hom ▷ W ≫ (X ◁ (L Y m ▷ Z ≫ R Z (Y ⊗ m))) ▷ W ≫
        L X ((Y ⊗ m) ⊗ Z) ▷ W ≫ R W (X ⊗ (Y ⊗ m) ⊗ Z) := by
  rw [right_tensor_assoc, ← right_natural_assoc, ← right_natural,
    ← comp_whiskerRight_assoc (R Z _), ← comp_whiskerRight_assoc]
  rw [whiskerRight_tensor, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, inner]
  simp only [comp_whiskerRight, Category.assoc]

/-- A bimodule functor passes through every pure action. -/
def ofBimodule : SandwichLineator (G) where
  iso P m := whiskerRightIso (μₗIso (G) P.1 m) P.2.unmop ≪≫ μₗIso (G) P.2 (P.1 ⊗ m)
  left := by
    rintro ⟨X, ⟨Y⟩⟩ ⟨U, ⟨V⟩⟩ ⟨f,g⟩ m
    change ((f ▷ (G).obj m) ⊗ₘ g.unmop) ≫ L U m ▷ V ≫ R V (U ⊗ m) =
      (L X m ▷ Y ≫ R Y (X ⊗ m)) ≫ (G).map ((f ▷ m) ⊗ₘ g.unmop)
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, left_map,
      comp_whiskerRight, Category.assoc, right_natural, whisker_exchange_assoc,
      right_map_assoc, Category.assoc, ← (G).map_comp, ← tensorHom_def']
  right := by
    rintro ⟨X, ⟨Y⟩⟩ m n f
    change (X ◁ (G).map f) ▷ Y ≫ L X n ▷ Y ≫ R Y (X ⊗ n) =
      (L X m ▷ Y ≫ R Y (X ⊗ m)) ≫ (G).map ((X ◁ f) ▷ Y)
    rw [← comp_whiskerRight_assoc, left_natural, comp_whiskerRight,
      Category.assoc, right_natural, Category.assoc]
  assoc := by
    rintro ⟨X, ⟨W⟩⟩ ⟨Y, ⟨Z⟩⟩ m
    simp only [sandwichAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Functor.map_comp, Category.assoc]
    exact outer B X Y Z W m

/-- The restriction along `X ↦ (X,1)` gives the original left lineator. -/
theorem ofBimodule_l (X m : C) : ((ofBimodule B).l X m).hom = L X m := by
  have unit : (ρ_ ((G).obj (X ⊗ m))).hom =
      R (𝟙_ C) (X ⊗ m) ≫ (G).map (ρ_ (X ⊗ m)).hom :=
    μₗ_unitality (C := Cᴹᵒᵖ) (G) (X ⊗ m)
  change (ρ_ (X ⊗ (G).obj m)).inv ≫
    (L X m ▷ (𝟙_ C) ≫ R (𝟙_ C) (X ⊗ m)) ≫ (G).map (ρ_ (X ⊗ m)).hom = _
  rw [Category.assoc, ← unit, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The restriction along `Y ↦ (1,Y)` gives the original right lineator. -/
theorem ofBimodule_r (Y m : C) : ((ofBimodule B).r Y m).hom = R Y m := by
  have unit : (λ_ ((G).obj m)).hom = L (𝟙_ C) m ≫ (G).map (λ_ m).hom :=
    μₗ_unitality (C := C) (G) m
  change (λ_ ((G).obj m)).inv ▷ Y ≫
    (L (𝟙_ C) m ▷ Y ≫ R Y ((𝟙_ C) ⊗ m)) ≫ (G).map ((λ_ m).hom ▷ Y) = _
  rw [Category.assoc, ← right_natural, ← comp_whiskerRight_assoc (L _ _), ← unit,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end SandwichLineator
end CatLib.InternalHochschild
