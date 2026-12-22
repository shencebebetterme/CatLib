/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:56:48 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Interchange
public import CatLib.FusionCategory.Pointed.TwistRigidity
public import CatLib.TwoCategory.Modules.Relative.Actions

/-! # Commuting translations induced by disjoint grading factors -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Interchange
open CategoryTheory MonoidalCategory MonoidalOpposite RelativeHalfBraiding
open TwistedGradedVec Functor.LaxMonoidal
open scoped Classical
universe u
variable {k Γ : Type u} [Field k] [Group Γ]
local notation "T" => Untwisted k Γ
local notation "W" => (Untwisted k Γ)ᴹᵒᵖ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {X Y Z : (Untwisted k Γ)ᴹᵒᵖ}

def changeOrder (X Y : W) : X ⊗ Y ⟶ Y ⊗ X :=
  Quiver.Hom.mop (ObjectProperty.homMk (P := IsFinite k Γ) (flip Y.unmop.obj X.unmop.obj))

def changeIso (p : Compatible Y.unmop.obj X.unmop.obj) : X ⊗ Y ≅ Y ⊗ X :=
  (ObjectProperty.isoMk (IsFinite k Γ) (X := (X ⊗ Y).unmop) (Y := (Y ⊗ X).unmop)
    (swap p)).mop

theorem change_left (f : X ⟶ Y) (Z : W) :
    f ▷ Z ≫ changeOrder Y Z = changeOrder X Z ≫ Z ◁ f := by
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  exact natural_right Z.unmop.obj f.unmop.hom

theorem change_right (X : W) (f : Y ⟶ Z) :
    X ◁ f ≫ changeOrder X Z = changeOrder X Y ≫ f ▷ X := by
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  exact natural_left f.unmop.hom X.unmop.obj

theorem change_unit_left (X : W) :
    changeOrder (𝟙_ W) X = (λ_ X).hom ≫ (ρ_ X).inv := by
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  exact right_unit X.unmop.obj

theorem change_unit_right (X : W) :
    changeOrder X (𝟙_ W) = (ρ_ X).hom ≫ (λ_ X).inv := by
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  exact left_unit X.unmop.obj

theorem change_tests (p : Compatible Y.unmop.obj X.unmop.obj)
    (q : Compatible Z.unmop.obj X.unmop.obj) :
    changeOrder X (Y ⊗ Z) = (crossTests (changeIso p) (changeIso q)).hom := by
  have e : (α_ X Y Z).hom ≫ changeOrder X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      changeOrder X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ changeOrder X Z := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    exact reverse q p
  apply (cancel_epi (α_ X Y Z).hom).mp
  apply (cancel_mono (α_ Y Z X).hom).mp
  simpa only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]
    using! e

theorem change_product (p : Compatible Z.unmop.obj X.unmop.obj)
    (q : Compatible Z.unmop.obj Y.unmop.obj) :
    changeOrder (X ⊗ Y) Z = (crossProduct (changeIso p) (changeIso q)).hom := by
  have e : (α_ X Y Z).inv ≫ changeOrder (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ changeOrder Y Z ≫ (α_ X Z Y).inv ≫ changeOrder X Z ▷ Y := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    exact hexagon q p
  apply (cancel_epi (α_ X Y Z).inv).mp
  apply (cancel_mono (α_ Z X Y).inv).mp
  simpa only [crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]
    using! e

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (F : A ⥤ (Untwisted k Γ)ᴹᵒᵖ) (J : B ⥤ (Untwisted k Γ)ᴹᵒᵖ) [F.Monoidal] [J.Monoidal]

def commuting (p : ∀ a b, Compatible (F.obj a).unmop.obj (J.obj b).unmop.obj) :
    CommutingTranslations F J where
  swap a b := changeIso (p a b)
  natL f b := change_right (J.obj b) (F.map f)
  natR a {_ _} f := change_left (J.map f) (F.obj a)
  tensorL a a' b := by
    exact (change_right (J.obj b) (μ F a a')).trans
      (by rw [change_tests (p a b) (p a' b)])
  tensorR a b b' := by
    exact (change_left (μ J b b') (F.obj a)).trans
      (by rw [change_product (p a b) (p a b')])
  unitL b := by
    exact (change_right (J.obj b) (ε F)).trans (by rw [change_unit_right,Category.assoc])
  unitR a := by
    exact (change_left (ε J) (F.obj a)).trans (by rw [change_unit_left,Category.assoc])

end CatLib.GradedVec.Interchange
