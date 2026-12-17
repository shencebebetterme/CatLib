/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:14:00 +08:00
-/
module

public import CatLib.FusionCategory.Center.HopfBimoduleCrossing
public import CatLib.TensorCategory.Module.EnvelopingCenter

/-! # Reading off the central structure from the pure translations

The crossing of a regular module functor is the ratio of its two
lineators evaluated at the unit. Mathlib orients a half-braiding in the
opposite direction from the map in EGNO (9.6).
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open InternalHochschild InternalHochschild.SandwichLineator
open scoped MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C]
  {P : C × Cᴹᵒᵖ ⥤ E} [P.Monoidal] (r : RegularEnvelopingAction P)
  (F : ModuleFunctor E C C)

local notation "U" => 𝟙_ C
local notation "L" => leftSection (exterior P) (exteriorOrbit P r)
local notation "R" => rightSection (exterior P) (exteriorOrbit P r)

private theorem pure_left (Y : C) :
    (translateLeft P r Y _).inv ≫ (sectionComparison F ((L).app Y)).hom =
      ((r.restrict F).l Y (U)).hom ≫ F.toFunctor.map (ρ_ Y).hom := by
  have e : ((L).app Y).hom =
      (r.iso (lPair Y) (U)).hom ≫ (ρ_ (Y ⊗ (U))).hom ≫ (ρ_ Y).hom := by
    change 𝟙 _ ≫ ((r.iso (lPair Y) (U)).hom ≫ (ρ_ Y).hom ▷ (U)) ≫ (ρ_ Y).hom = _
    rw [Category.id_comp, Category.assoc]
    congr 1
    monoidal
  simp only [translateLeft, sectionComparison, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, e,
    SandwichLineator.l, adapt, lIso, RegularEnvelopingAction.restrict, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rfl

private theorem pure_right (Y : C) :
    (translateRight P r Y _).inv ≫ (sectionComparison F ((R).app Y)).hom =
      ((r.restrict F).r Y (U)).hom ≫ F.toFunctor.map (λ_ Y).hom := by
  have e : ((R).app Y).hom =
      (r.iso (rPair Y) (U)).hom ≫ (λ_ (U)).hom ▷ Y ≫ (λ_ Y).hom := by
    change 𝟙 _ ≫ ((r.iso (rPair Y) (U)).hom ≫ (ρ_ (U)).hom ▷ Y) ≫ (λ_ Y).hom = _
    rw [Category.id_comp, Category.assoc]
    congr 1
    monoidal
  simp only [translateRight, sectionComparison, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, e,
    SandwichLineator.r, adapt, rIso, RegularEnvelopingAction.restrict, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rfl

local notation "W" => BimoduleFunctor.regularCenter C

private theorem regular_right (Z : Center C) (Y : C) :
    μₗ ((W).obj Z).unmop.toFunctor (mop Y) (U) ≫
      (λ_ Y).hom ▷ Z.1 ≫ (Z.2.β Y).inv = (λ_ Z.1).hom ▷ Y := by
  apply (cancel_epi (δₗ ((W).obj Z).unmop.toFunctor (mop Y) (U))).mp
  rw [δₗ_comp_μₗ_assoc, BimoduleFunctor.regularCenter_rightLineator]
  simp only [leftUnitor_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    leftUnitor_naturality]

/-- Evaluating an identification of bimodule functors at the unit gives
an isomorphism intertwining the ratio of the lineators and the actual
half-braiding. -/
theorem tensorCrossing_regular {Z : Center C}
    (t : r.split F ⟶ ((W).obj Z).unmop) (Y : C) :
    (tensorCrossing P r F Y).hom ≫ (t.hom.app (U) ≫ (λ_ Z.1).hom) ▷ Y =
      Y ◁ (t.hom.app (U) ≫ (λ_ Z.1).hom) ≫ (Z.2.β Y).inv := by
  have l : ((r.restrict F).l Y (U)).hom ≫ t.hom.app (Y ⊗ (U)) =
      Y ◁ t.hom.app (U) ≫ (α_ Y (U) Z.1).inv := t.left Y (U)
  have b : ((r.restrict F).r Y (U)).hom ≫ t.hom.app ((U) ⊗ Y) =
      t.hom.app (U) ▷ Y ≫ μₗ ((W).obj Z).unmop.toFunctor (mop Y) (U) := t.right (mop Y) (U)
  have left : (translateLeft P r Y _).inv ≫ (sectionComparison F ((L).app Y)).hom ≫
      t.hom.app Y = Y ◁ (t.hom.app (U) ≫ (λ_ Z.1).hom) := by
    rw [← Category.assoc, pure_left, Category.assoc]
    erw [t.hom.naturality (ρ_ Y).hom, ← Category.assoc, l, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    congr 1
    change _ ≫ (ρ_ Y).hom ▷ Z.1 = _
    monoidal
  have right : (translateRight P r Y _).inv ≫ (sectionComparison F ((R).app Y)).hom ≫
      t.hom.app Y ≫ (Z.2.β Y).inv = (t.hom.app (U) ≫ (λ_ Z.1).hom) ▷ Y := by
    rw [← Category.assoc, pure_right, Category.assoc]
    erw [reassoc_of% (t.hom.naturality (λ_ Y).hom), ← Category.assoc, b, Category.assoc,
      MonoidalCategory.comp_whiskerRight]
    exact congrArg (t.hom.app (U) ▷ Y ≫ ·) (regular_right Z Y)
  rw [← right, ← left]
  simp only [tensorCrossing, sectionCrossing, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

end CatLib.HopfBimodule
