/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:54:52 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.MultifusionCoordinates

/-! # The tensor differential in pentagon coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite DavydovYetter Words Opposite
open scoped CategoryTheory.Prod
attribute [local instance] tupleCategory FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
local notation "W" => Multilinear.Word Cᴹᵒᵖ
local notation "D" x => ((unmop x)ᘁ : C)

/-- The right-associated two-cochain on a pair of dual labels. -/
def twoWord (a : TwoCochain (𝟭 C)) : WordEnd C 2 := fun w =>
  (trimTwo k (D w.1) (D w.2.1)).hom ≫ a.atTensor _ _ ≫ (trimTwo k (D w.1) (D w.2.1)).inv

/-- The right-associated three-cochain on a triple of dual labels. -/
def threeWord (a : AssociatorCochain C) : WordEnd C 3 := fun w =>
  (trimThree k (D w.1) (D w.2.1) (D w.2.2.1)).hom ≫ (α_ _ _ _).inv ≫ a.atTriple _ _ _ ≫
    (trimThree k (D w.1) (D w.2.1) (D w.2.2.1)).inv

theorem coordinates_unpackTwo (t : tensorTerm k C 2) :
    (tensorCoordinates k C 2 t).val = twoWord k (unpackTwo k t) := by
  funext w
  obtain ⟨x,y,⟨⟩⟩ := w
  change ((D x) ◁ (D y) ◁ 𝟙 (𝟙_ C)) ≫ t.app (D x,D y,PUnit.unit) ≫ ((D x) ◁ (D y) ◁ 𝟙 (𝟙_ C)) = _
  have e : ((D x) ◁ (D y) ◁ 𝟙 (𝟙_ C)) = 𝟙 _ := by simp
  erw [e,Category.id_comp,Category.comp_id]
  simp [twoWord,unpackTwo,TwoCochain.atTensor,TwoCochain.atPair]

theorem coordinates_packThree (c : AssociatorCochain C) :
    (tensorCoordinates k C 3 (packThree k c)).val = threeWord k c := by
  funext w
  obtain ⟨x,y,z,⟨⟩⟩ := w
  change ((D x) ◁ (D y) ◁ (D z) ◁ 𝟙 (𝟙_ C)) ≫ (packThree k c).app (D x,D y,D z,PUnit.unit) ≫ ((D x) ◁ (D y) ◁ (D z) ◁ 𝟙 (𝟙_ C)) = _
  have e : ((D x) ◁ (D y) ◁ (D z) ◁ 𝟙 (𝟙_ C)) = 𝟙 _ := by simp
  erw [e,Category.id_comp,Category.comp_id]
  simp [packThree,threeWord]

end CatLib.InternalHochschild
