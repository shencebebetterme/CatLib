/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:45:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Unit
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor

/-! # Inverting the crossing by a left dual in the source -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]
variable (P : Relative U) (X : C)

variable [∀ A : D, HasRightDual (U.obj A)]
local notation "Z" => Universal.obj (P X)

def across (A B : D) : Z ⊗ (U.obj A ⊗ U.obj B) ⟶ (U.obj A ⊗ U.obj B) ⊗ Z :=
  (α_ _ _ _).inv ≫ P.crossing X A ▷ U.obj B ≫ (α_ _ _ _).hom ≫
    U.obj A ◁ P.crossing X B ≫ (α_ _ _ _).inv

theorem across_eq (A B : D) :
    P.across X A B = Z ◁ μ U A B ≫ P.crossing X (A ⊗ B) ≫ δ U A B ▷ Z := by
  have e := P.crossing_tensor X A B
  rw [r,l,assoc] at e
  unfold across
  rw [← assoc (P.crossing X A ▷ _),← assoc _ (U.obj A ◁ _),assoc (P.crossing X A ▷ _),
    ← e]
  simp

theorem hexagon (A B : D) :
    Z ◁ μ U A B ≫ P.crossing X (A ⊗ B) = P.across X A B ≫ μ U A B ▷ Z := by
  rw [P.across_eq,assoc,assoc,← comp_whiskerRight]
  simp

theorem cap (A B : D) [ExactPairing A B] :
    let := mapExactPairing U A B
    P.across X B A ≫ ε_ (U.obj A) (U.obj B) ▷ Z =
      Z ◁ ε_ (U.obj A) (U.obj B) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv := by
  let := mapExactPairing U A B
  change P.across X B A ≫ (μ U B A ≫ U.map (ε_ A B) ≫ η U) ▷ Z =
    Z ◁ (μ U B A ≫ U.map (ε_ A B) ≫ η U) ≫ _ ≫ _
  rw [comp_whiskerRight,← assoc,← P.hexagon,comp_whiskerRight,assoc,← assoc (P.crossing _ _),
    ← P.crossing_natural,assoc,whiskerLeft_comp,whiskerLeft_comp,assoc,assoc]
  have h := P.crossing_unit X =≫ (λ_ Z).inv
  simpa only [assoc,Iso.hom_inv_id,comp_id] using
    congrArg (fun f => Z ◁ μ U B A ≫ Z ◁ U.map (ε_ A B) ≫ f) h

theorem cup (A B : D) [ExactPairing A B] :
    let := mapExactPairing U A B
    Z ◁ η_ (U.obj A) (U.obj B) ≫ P.across X A B =
      (ρ_ Z).hom ≫ (λ_ Z).inv ≫ η_ (U.obj A) (U.obj B) ▷ Z := by
  let := mapExactPairing U A B
  have h : Z ◁ ε U ≫ P.crossing X (𝟙_ D) = (ρ_ Z).hom ≫ (λ_ Z).inv ≫ ε U ▷ Z := by
    apply (cancel_mono (η U ▷ Z ≫ (λ_ Z).hom)).mp
    rw [assoc,P.crossing_unit X,← whiskerLeft_comp_assoc,ε_η,assoc,assoc,← comp_whiskerRight_assoc]
    simp
  change Z ◁ (ε U ≫ U.map (η_ A B) ≫ δ U A B) ≫ P.across X A B =
    _ ≫ _ ≫ (ε U ≫ U.map (η_ A B) ≫ δ U A B) ▷ Z
  rw [P.across_eq,← whiskerLeft_comp_assoc,assoc,assoc,δ_μ,comp_id,
    whiskerLeft_comp,assoc,reassoc_of% P.crossing_natural X (η_ A B),← assoc,h]
  simp only [comp_whiskerRight,assoc]

def reverse (A : D) [HasLeftDual A] : U.obj A ⊗ Z ⟶ Z ⊗ U.obj A :=
  let := mapExactPairing U (ᘁA) A
  (ρ_ _).inv ≫ (U.obj A ⊗ Z) ◁ η_ (U.obj (ᘁA)) (U.obj A) ⊗≫
    (U.obj A ◁ P.crossing X (ᘁA)) ▷ U.obj A ⊗≫
    ε_ (U.obj (ᘁA)) (U.obj A) ▷ (Z ⊗ U.obj A) ⊗≫ 𝟙 _

theorem crossing_reverse (A : D) [HasLeftDual A] :
    P.crossing X A ≫ P.reverse X A = 𝟙 _ := by
  let L := ᘁA
  let := mapExactPairing U L A
  let Y := U.obj A
  let W := U.obj L
  calc
    _ = 𝟙 _ ⊗≫ (P.crossing X A ▷ (𝟙_ C) ≫ (Y ⊗ Z) ◁ η_ W Y) ⊗≫
        (Y ◁ P.crossing X L) ▷ Y ⊗≫ ε_ W Y ▷ (Z ⊗ Y) ⊗≫ 𝟙 _ := by
      dsimp [reverse,Y,W,L]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ⊗ Y) ◁ η_ W Y ⊗≫ (P.across X A L ≫ ε_ W Y ▷ Z) ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange,across]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (Y ◁ η_ W Y ⊗≫ ε_ W Y ▷ Y) ⊗≫ 𝟙 _ := by
      rw [P.cap X L A]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

theorem reverse_crossing (A : D) [HasLeftDual A] :
    P.reverse X A ≫ P.crossing X A = 𝟙 _ := by
  let L := ᘁA
  let := mapExactPairing U L A
  let Y := U.obj A
  let W := U.obj L
  calc
    _ = 𝟙 _ ⊗≫ (Y ⊗ Z) ◁ η_ W Y ⊗≫ (Y ◁ P.crossing X L) ▷ Y ⊗≫
        (ε_ W Y ▷ (Z ⊗ Y) ≫ (𝟙_ C) ◁ P.crossing X A) ⊗≫ 𝟙 _ := by
      dsimp [reverse,Y,W,L]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (Z ◁ η_ W Y ≫ P.across X L A) ⊗≫ ε_ W Y ▷ (Y ⊗ Z) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange,across]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ η_ W Y ⊗≫ ε_ W Y ▷ Y) ▷ Z ⊗≫ 𝟙 _ := by
      rw [P.cup X L A]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

def half [LeftRigidCategory D] : RelativeHalfBraiding U Z where
  β A := ⟨P.crossing X A,P.reverse X A,P.crossing_reverse X A,P.reverse_crossing X A⟩
  naturality := P.crossing_natural X
  monoidal A B := by
    simpa only [across,assoc] using! P.hexagon X A B

end Relative
end CatLib.HopfDouble
