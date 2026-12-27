/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:18:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralPlacement

/-! # The tensor comparison at the neutral unit -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory BimoduleFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P : PicardMultiplication k G C} (a : P.CoherentReassociation) (b : P.NeutralCharge)
local notation "K" => a.pieces
local notation "U" => 𝟙_ (K)
local notation "J" => a.marking
local notation "Z" => central a b
local notation "F" => (Z) ⋙ Center.forget (K)
local notation "E" => placing a b
local notation "p" X:max m:max => Iso.hom (placeLeft E X m)
local notation "i" X:max => Iso.hom (placement a b X)

theorem placement_natural {X Y : C} (f : X ⟶ Y) :
    (F).map f ≫ i Y = i X ≫ (J).map f := by
  let : (tensorRight (U)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso _).symm
  apply (tensorRight (U)).map_injective
  apply (cancel_epi (p X (U))).mp
  change _ ≫ (_ ≫ _) ▷ (U) = _ ≫ (_ ≫ _) ▷ (U)
  have q : P.leftActMap f (U) ≫ p Y (U) = p X (U) ≫ (F).map f ▷ (U) :=
    placeLeft_charge E f (U)
  rw [comp_whiskerRight,comp_whiskerRight,Functor.comp_map,← reassoc_of% q,a.placement_left,
    a.placement_left_assoc,a.left_natural]

def placementIso : (F) ≅ (J) :=
  NatIso.ofComponents (a.placement b) (fun f => a.placement_natural b f)

@[reassoc] theorem place_tensor (X Y : C) (m : K) :
    P.leftActComp X Y m ≫ p (X ⊗ Y) m =
      (a.L X).map (p Y m) ≫ p X (((Z).obj Y).1 ⊗ m) ≫
        (α_ (((Z).obj X).1) (((Z).obj Y).1) m).inv ≫ μ (F) X Y ▷ m := by
  have w : μ (F) X Y = (μ (Z) X Y).f := by
    change 𝟙 _ ≫ (μ (Z) X Y).f = _
    rw [Category.id_comp]
  rw [w]
  exact placeLeft_tensor E X Y m

theorem placement_tensor (X Y : C) :
    μ (F) X Y ≫ i (X ⊗ Y) = (i X ⊗ₘ i Y) ≫ μ (J) X Y := by
  let : (tensorRight (U)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso _).symm
  apply (tensorRight (U)).map_injective
  let m := 𝟙_ K
  have q : (a.L X).map (p Y m) ≫ p X (((Z).obj Y).1 ⊗ m) ≫ (α_ (((Z).obj X).1) (((Z).obj Y).1) m).inv ≫
        μ (F) X Y ▷ m ≫ i (X ⊗ Y) ▷ m =
      (a.L X).map (p Y m) ≫ p X (((Z).obj Y).1 ⊗ m) ≫ (α_ (((Z).obj X).1) (((Z).obj Y).1) m).inv ≫
        (i X ⊗ₘ i Y) ▷ m ≫ μ (J) X Y ▷ m := by
    have n := (a.unitMove X).leftIso_natural (a.unitMark X) (i Y ▷ m)
    change (a.L X).map (i Y ▷ m) ≫ (a.left X ((J).obj Y ⊗ m)).hom =
      (a.left X (((Z).obj Y).1 ⊗ m)).hom ≫ (J).obj X ◁ (i Y ▷ m) at n
    rw [← a.place_tensor_assoc b X Y m,a.placement_left,← a.left_assoc,MonoidalCategory.tensorHom_def,comp_whiskerRight,
      Category.assoc (i X ▷ _ ▷ m),← associator_inv_naturality_left_assoc,
      ← associator_inv_naturality_middle_assoc,a.placement_left_assoc,← reassoc_of% n,
      ← CategoryTheory.Functor.map_comp_assoc,a.placement_left]
  simp only [cancel_epi] at q
  change (_ ≫ _) ▷ m = (_ ≫ _) ▷ m
  rw [comp_whiskerRight,comp_whiskerRight]
  exact q

instance : (a.placementIso b).hom.IsMonoidal :=
  isMonoidal_of_tensor _ (a.placement_tensor b)

end CatLib.PicardMultiplication.CoherentReassociation
