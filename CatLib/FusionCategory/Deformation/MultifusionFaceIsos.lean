/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:57:39 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.MultifusionFaces
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Rebracketing the low-degree faces of the tensor complex -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite DavydovYetter Words
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
local notation "D" x => ((unmop x)ᘁ : C)

/-- Conjugation from the chosen target coordinates to the source coordinates. -/
abbrev inCoordinates {X Y : C} (i : X ≅ Y) (f : Y ⟶ Y) : X ⟶ X := i.hom ≫ f ≫ i.inv

/-- A natural square and a comparison between coordinate systems induce the same endomorphism. -/
theorem inCoordinates_of_natural {X Y Z : C} (i : X ≅ Y) (j : X ≅ Z) (e : Z ≅ Y)
    (f : Y ⟶ Y) (g : Z ⟶ Z) (h : j.hom ≫ e.hom = i.hom) (nat : e.hom ≫ f = g ≫ e.hom) :
    inCoordinates i f = inCoordinates j g := by
  have hi : i = j ≪≫ e := Iso.ext h.symm
  subst i
  simp only [inCoordinates,Iso.trans_hom,Iso.trans_inv,Category.assoc]
  rw [← Category.assoc e.hom f,nat,Category.assoc,Iso.hom_inv_id_assoc]

/-- Remove the empty tensor from a fourfold right-associated word. -/
def trimFour (X Y Z V : C) : X ⊗ (Y ⊗ (Z ⊗ (V ⊗ 𝟙_ C))) ≅ X ⊗ (Y ⊗ (Z ⊗ V)) :=
  whiskerLeftIso X (trimThree k Y Z V)

section
variable (x y z : Cᴹᵒᵖ)
local notation "W₃" => (x,y,z,PUnit.unit)


/-- The first merge of a triple in coordinates without a trailing unit. -/
theorem firstMergeTwo :
    (trimThree k (D x) (D y) (D z)).hom ≫ (α_ _ _ _).inv ≫ (coefficientDualIso x y).hom ▷ (D z) =
      (mergePair 1 (0 : Fin 2) W₃).hom.1 ≫ (trimTwo k (D (x ⊗ y)) (D z)).hom := by
  change _ = ((α_ (D x) (D y) ((D z) ⊗ 𝟙_ C)).inv ≫ (coefficientDualIso x y).hom ▷ _) ≫ _
  simp only [trimThree,trimTwo,MonoidalCategory.whiskerLeftIso]
  simp only [Category.assoc,associator_inv_naturality_right_assoc,whisker_exchange]

/-- The second merge of a triple in coordinates without a trailing unit. -/
theorem secondMergeTwo :
    (trimThree k (D x) (D y) (D z)).hom ≫ (D x) ◁ (coefficientDualIso y z).hom =
      (mergePair 1 (1 : Fin 2) W₃).hom.1 ≫ (trimTwo k (D x) (D (y ⊗ z))).hom := by
  change _ = (D x) ◁ ((α_ (D y) (D z) (𝟙_ C)).inv ≫ (coefficientDualIso y z).hom ▷ (𝟙_ C)) ≫ _
  simp only [trimThree,trimTwo,MonoidalCategory.whiskerLeftIso]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, Category.assoc,rightUnitor_naturality, ← Category.assoc]
  congr 2
  monoidal_coherence

/-- Exposing the last factor after removing the trailing unit. -/
theorem lastSplitTwo :
    (trimThree k (D x) (D y) (D z)).hom ≫ (α_ _ _ _).inv =
      (splitPair 2 (x,y,PUnit.unit) z).hom.1 ≫ (trimTwo k (D x) (D y)).hom ▷ (D z) := by
  change _ = ((D x) ◁ ((D y) ◁ ((ρ_ (D z)).hom ≫ (λ_ (D z)).inv) ≫ (α_ _ _ _).inv) ≫
    (α_ _ _ _).inv) ≫ _
  simp only [trimThree,trimTwo,MonoidalCategory.whiskerLeftIso]
  monoidal_coherence

variable (v : Cᴹᵒᵖ)
local notation "W₄" => (x,y,z,v,PUnit.unit)

/-- The first merge of a quadruple. -/
theorem firstMergeThree :
    (trimFour k (D x) (D y) (D z) (D v)).hom ≫ (α_ _ _ _).inv ≫
      (coefficientDualIso x y).hom ▷ ((D z) ⊗ (D v)) =
      (mergePair 2 0 W₄).hom.1 ≫ (trimThree k (D (x ⊗ y)) (D z) (D v)).hom := by
  change (D x) ◁ (D y) ◁ (trimTwo k (D z) (D v)).hom ≫ _ ≫ _ =
    ((α_ (D x) (D y) _).inv ≫ (coefficientDualIso x y).hom ▷ _) ≫
      (D (x ⊗ y)) ◁ (trimTwo k (D z) (D v)).hom
  simp only [Category.assoc,associator_inv_naturality_right_assoc,whisker_exchange]

/-- The middle merge of a quadruple. -/
theorem secondMergeThree :
    (trimFour k (D x) (D y) (D z) (D v)).hom ≫ (D x) ◁ (α_ _ _ _).inv ≫
      (D x) ◁ ((coefficientDualIso y z).hom ▷ (D v)) =
      (mergePair 2 1 W₄).hom.1 ≫ (trimThree k (D x) (D (y ⊗ z)) (D v)).hom := by
  change (D x) ◁ (trimThree k (D y) (D z) (D v)).hom ≫ _ ≫ _ =
    (D x) ◁ (mergePair 1 0 (y,z,v,PUnit.unit)).hom.1 ≫ (D x) ◁ (trimTwo k (D (y⊗z)) (D v)).hom
  simpa only [whiskerLeft_comp] using congrArg (fun f => (D x) ◁ f) (firstMergeTwo k y z v)

/-- The final merge of a quadruple. -/
theorem thirdMergeThree :
    (trimFour k (D x) (D y) (D z) (D v)).hom ≫ (D x) ◁ (D y) ◁ (coefficientDualIso z v).hom =
      (mergePair 2 2 W₄).hom.1 ≫ (trimThree k (D x) (D y) (D (z ⊗ v))).hom := by
  change (D x) ◁ (trimThree k (D y) (D z) (D v)).hom ≫ _ =
    (D x) ◁ (mergePair 1 1 (y,z,v,PUnit.unit)).hom.1 ≫ (D x) ◁ (trimTwo k (D y) (D (z⊗v))).hom
  simpa only [whiskerLeft_comp] using congrArg (fun f => (D x) ◁ f) (secondMergeTwo k y z v)

/-- Exposing the last factor of a fourfold tensor product. -/
theorem lastSplitThree :
    (trimFour k (D x) (D y) (D z) (D v)).hom ≫ (D x) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv =
      (splitPair 3 (x,y,z,PUnit.unit) v).hom.1 ≫ (trimThree k (D x) (D y) (D z)).hom ▷ (D v) := by
  change _ = ((D x) ◁ (splitPair 2 (y,z,PUnit.unit) v).hom.1 ≫ (α_ _ _ _).inv) ≫ _
  change _ = ((D x) ◁ ((D y) ◁ ((D z) ◁ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv) ≫
    (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ _
  simp only [trimFour,trimThree,trimTwo,MonoidalCategory.whiskerLeftIso]
  monoidal_coherence

end
end CatLib.InternalHochschild
