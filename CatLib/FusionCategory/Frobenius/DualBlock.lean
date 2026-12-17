/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:29:06 +08:00
-/
module

public import CatLib.Modular.NormalizedDualMates
public import CatLib.TensorCategory.Distinguished.RadfordPowerCoherence

/-! # Dualizing a braid without reversing the list of labels

After the tensor comparison for right duals reverses each pair,
cross the two factors to restore their order. The resulting comparison
takes a crossing to the inverse crossing in the second category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DualBlock
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter BraidedFusionTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
variable {A B X Y U V A' B' X' Y' U' V' : C}

def pair (X Y : C) : ((X ⊗ Y)ᘁ : C) ≅ (Xᘁ : C) ⊗ (Yᘁ : C) :=
  rightDualTensorIso X Y ≪≫ β_ (Yᘁ : C) (Xᘁ : C)

@[reassoc]
theorem natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g)ᘁ ≫ (pair X Y).hom = (pair X' Y').hom ≫ (fᘁ ⊗ₘ gᘁ) := by
  simp only [pair,Iso.trans_hom,Category.assoc]
  rw [← Category.assoc,rightDualTensor_natural,Category.assoc,braiding_naturality]

omit [RigidCategory C] in
theorem triple (X Y Z : C) :
    (α_ Z Y X).hom ≫ (β_ Z (Y ⊗ X)).hom ≫ (β_ Y X).hom ▷ Z =
      (β_ (Z ⊗ Y) X).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv := by
  rw [← braiding_naturality_right,braiding_tensor_right_hom,braiding_tensor_left_hom]
  simp only [Category.assoc]

@[reassoc]
theorem assoc (X Y Z : C) :
    (α_ X Y Z).homᘁ ≫ (pair (X ⊗ Y) Z).hom ≫ (pair X Y).hom ▷ (Zᘁ : C) =
      (pair X (Y ⊗ Z)).hom ≫ (Xᘁ : C) ◁ (pair Y Z).hom ≫
        (α_ (Xᘁ : C) (Yᘁ : C) (Zᘁ : C)).inv := by
  simp only [pair,Iso.trans_hom,comp_whiskerRight,whiskerLeft_comp,Category.assoc]
  rw [← braiding_naturality_right_assoc,← braiding_naturality_left_assoc,
    ← Category.assoc _ _ ((β_ _ _).hom ≫ _),← Category.assoc,
    Radford.rightDualTensor_associativity]
  simp only [Category.assoc,triple]

/-- Two maps on the two labels preserve their dual pairing. -/
def Compatible (a : (Aᘁ : C) ≅ A') (b : (Bᘁ : C) ≅ B') (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  fᘁ ≫ a.hom ≫ g = b.hom

def combine (a : (Aᘁ : C) ≅ A') (b : (Bᘁ : C) ≅ B') :
    ((A ⊗ B)ᘁ : C) ≅ A' ⊗ B' := pair A B ≪≫ (a ⊗ᵢ b)

variable {a : (Aᘁ : C) ≅ A'} {b : (Bᘁ : C) ≅ B'} {u : (Uᘁ : C) ≅ U'}
    {f : A ⟶ B} {g : A' ⟶ B'}

omit [BraidedCategory C] in
theorem Compatible.comp {p : B ⟶ U} {q : B' ⟶ U'}
    (h : Compatible a b f g) (k : Compatible b u p q) : Compatible a u (f ≫ p) (g ≫ q) := by
  unfold Compatible at *
  rw [← h] at k
  simpa only [comp_rightAdjointMate,Category.assoc] using k

omit [BraidedCategory C] in
theorem Compatible.symm {p : B ⟶ A} {q : B' ⟶ A'}
    (h : Compatible a b f g) (hq : g ≫ q = 𝟙 A') (hf : f ≫ p = 𝟙 A) :
    Compatible b a p q := by
  unfold Compatible at *
  rw [← h,Category.assoc,Category.assoc,hq,Category.comp_id,← Category.assoc,
    ← comp_rightAdjointMate,hf]
  simp

theorem Compatible.tensor {x : (Xᘁ : C) ≅ X'} {y : (Yᘁ : C) ≅ Y'}
    {p : X ⟶ Y} {q : X' ⟶ Y'} (h : Compatible a b f g) (k : Compatible x y p q) :
    Compatible (combine a x) (combine b y) (f ⊗ₘ p) (g ⊗ₘ q) := by
  unfold Compatible at *
  simp only [combine,Iso.trans_hom,tensorIso_hom,Category.assoc,natural_assoc,
    tensorHom_comp_tensorHom,h,k]

omit [BraidedCategory C] in
theorem identity (a : (Aᘁ : C) ≅ A') : Compatible a a (𝟙 _) (𝟙 _) := by
  simp [Compatible]

theorem swap (a : (Aᘁ : C) ≅ A') (b : (Bᘁ : C) ≅ B') :
    Compatible (combine a b) (combine b a) (β_ A B).hom (β_ B' A').inv := by
  simp only [Compatible,combine,pair,Iso.trans_hom,tensorIso_hom,Category.assoc,
    rightDualTensor_braiding_assoc]
  rw [← braiding_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

theorem associate (a : (Aᘁ : C) ≅ A') (b : (Bᘁ : C) ≅ B') (u : (Uᘁ : C) ≅ U') :
    Compatible (combine (combine a b) u) (combine a (combine b u))
      (α_ A B U).hom (α_ A' B' U').hom := by
  simp only [Compatible,combine,Iso.trans_hom,tensorIso_hom,Category.assoc]
  rw [← whiskerRight_comp_tensorHom,← whiskerLeft_comp_tensorHom]
  simp only [Category.assoc,assoc_assoc,associator_naturality,Iso.inv_hom_id_assoc]

end CatLib.Frobenius.DualBlock
