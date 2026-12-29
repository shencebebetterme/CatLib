/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:49:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwistMarking

/-! # Translation formulas for the comparison of two units

The two associators need agree only when the middle factor has neutral degree.
-/
@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    {P : PicardMultiplication k G C} (a : P.CoherentReassociation)
    (b : P.CoherentReassociation)

local notation "A" => a.pieces
local notation "B" => b.pieces
local notation "U" => 𝟙_ (A)
local notation "W" => 𝟙_ (B)
local notation "J" => CoherentReassociation.marking a
local notation "K" => CoherentReassociation.marking b
variable (p : a.UnitsAgree b)
local notation "δ" => CoherentReassociation.unitChange a b
local notation "i" => CoherentReassociation.markChange a b

theorem twist_agree {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z)
    (nz : IsNormalizedAssociator z) : a.UnitsAgree (a.twist hz) := by
  intro X Y Z h
  rw [a.twist_associator hz,h,nz.middle,one_smul]

@[reassoc] theorem unitMark_change (T : C) :
    (a.unitMark T).hom ≫ (i).hom.app T =
      (P.translateLeft T).map (δ).hom ≫ (b.unitMark T).hom :=
  (a.unitMark T).hom_inv_id_assoc _

include p in
theorem left_markChange (T : C) (X : a.pieces) :
    (a.left T X).hom ≫ (i).hom.app T ▷ X = (b.left T X).hom := by
  let L : A ⥤ A := P.translateLeft T
  let W' : A := W
  let m : U ⟶ W' := (δ).hom
  let x : B := X
  let l : W' ⊗ X ≅ X := λ_ x
  have e : (λ_ X).inv ≫ m ▷ X = l.inv :=
    (Iso.inv_comp_eq _).mpr ((Iso.eq_comp_inv l).mpr (a.left_unitChange b p X))
  have q : P.leftMove T (U) X ≫ L.map m ▷ X = L.map (m ▷ X) ≫ P.leftMove T W' X :=
    P.leftMove_first a.val T m X
  change (L.map (λ_ X).inv ≫ P.leftMove T (U) X ≫ (a.unitMark T).hom ▷ X) ≫ _ =
    L.map l.inv ≫ P.leftMove T W' X ≫ (b.unitMark T).hom ▷ x
  erw [Category.assoc,Category.assoc,← comp_whiskerRight,a.unitMark_change b,
    comp_whiskerRight,reassoc_of% q,← L.map_comp_assoc,e]
  rfl

include p in
theorem right_markChange (T : C) (X : a.pieces) :
    (a.right X T).hom ≫ X ◁ (i).hom.app T = (b.right X T).hom := by
  let L : A ⥤ A := P.translateLeft T
  let W' : A := W
  let m : U ⟶ W' := (δ).hom
  let x : B := X
  let Y : A := (P.translateRight T).obj X
  let r : Y ⊗ W' ≅ Y := ρ_ (show B from Y)
  have e : (ρ_ Y).inv ≫ Y ◁ m = r.inv :=
    (Iso.inv_comp_eq _).mpr ((Iso.eq_comp_inv r).mpr (a.right_unitChange b p Y))
  have q : P.balanceMove T X (U) ≫ X ◁ L.map m = Y ◁ m ≫ P.balanceMove T X W' :=
    P.balanceMove_second a.val T X m
  change ((ρ_ Y).inv ≫ P.balanceMove T X (U) ≫ X ◁ (a.unitMark T).hom) ≫ _ =
    r.inv ≫ P.balanceMove T X W' ≫ x ◁ (b.unitMark T).hom
  erw [Category.assoc,Category.assoc,← whiskerLeft_comp,a.unitMark_change b,
    whiskerLeft_comp,reassoc_of% q,← Category.assoc,e]
  rfl

end CatLib.PicardMultiplication.CoherentReassociation
