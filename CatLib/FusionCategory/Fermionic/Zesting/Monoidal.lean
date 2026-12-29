/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:25:15 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Maps
public import CatLib.FusionCategory.Fermionic.Zesting.Naturality

/-! # Monoidal structure of the zested homogeneous pieces -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}
variable {L : C → Prop} [Gluing L]

variable {hf : L f}
namespace Piece
local notation "P" => Piece hf

theorem hom_assoc (X Y Z : P) :
    hom (α_ X Y Z).hom = (assoc f (Gluing.weight L) X.odd Y.odd Z.odd X.obj Y.obj Z.obj).hom := rfl

theorem hom_assoc_inv (X Y Z : P) :
    hom (α_ X Y Z).inv = (assoc f (Gluing.weight L) X.odd Y.odd Z.odd X.obj Y.obj Z.obj).inv := rfl

theorem natural {X Y Z U V W : P} (x : X ⟶ U) (y : Y ⟶ V) (z : Z ⟶ W) :
    ((x ⊗ₘ y) ⊗ₘ z) ≫ (α_ U V W).hom = (α_ X Y Z).hom ≫ (x ⊗ₘ (y ⊗ₘ z)) := by
  by_cases a : X.odd = U.odd
  · by_cases b : Y.odd = V.odd
    · by_cases c : Z.odd = W.odd
      · apply ext
        rw [hom_comp,hom_comp,hom_assoc,hom_assoc,
          hom_map (x ⊗ₘ y) z (congrArg₂ Bool.xor a b) c,hom_map x (y ⊗ₘ z) a (congrArg₂ Bool.xor b c),
          hom_map x y a b,hom_map y z b c]
        obtain ⟨i,U,p⟩ := U
        obtain ⟨j,V,q⟩ := V
        obtain ⟨k,W,r⟩ := W
        dsimp only at a b c
        subst i j k
        simp only [eqToHom_refl,Category.comp_id]
        exact natural_assoc f (Gluing.weight L) (hom x) (hom y) (hom z) X.odd Y.odd Z.odd
      · simp [off c z]
    · simp [off b y]
  · simp [off a x]

theorem pent (W X Y Z : P) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  apply ext
  rw [hom_comp,hom_comp,hom_comp,
    hom_map _ _ (Bool.xor_assoc W.odd X.odd Y.odd) rfl,
    hom_map _ _ rfl (Bool.xor_assoc X.odd Y.odd Z.odd),
    hom_id,hom_id,hom_assoc,hom_assoc,hom_assoc,hom_assoc,hom_assoc,Category.assoc]
  exact pentagon f (Gluing.weight L) (Gluing.crossing hf)
    W.odd X.odd Y.odd Z.odd W.obj X.obj Y.obj Z.obj

instance monoidal : MonoidalCategory P := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := by
    rintro ⟨a,X,h⟩ ⟨b,Y,k⟩
    apply ext
    rw [on,hom_id,hom_id,hom_id]
    cases a <;> cases b <;> simp only [pair,id_tensorHom_id,whiskerLeft_id] <;> rfl)
  (id_tensorHom := by intros; rfl)
  (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := pair_comp)
  (associator_naturality := natural)
  (leftUnitor_naturality := by
    intro X Y g
    by_cases a : X.odd = Y.odd
    · apply ext
      rw [hom_comp,hom_comp,hom_map _ _ rfl a,hom_id]
      obtain ⟨b,Y,q⟩ := Y
      dsimp only at a
      subst b
      rw [eqToHom_refl,Category.comp_id]
      exact (show (𝟙 (𝟙_ C) ⊗ₘ hom g) ≫ (λ_ _).hom = (λ_ _).hom ≫ hom g by simp)
    · simp [off a g])
  (rightUnitor_naturality := by
    rintro ⟨a,X,h⟩ ⟨b,Y,k⟩ g
    by_cases t : a = b
    · subst b
      apply ext
      rw [hom_comp,hom_comp,hom_map g (𝟙 (𝟙_ P)) rfl rfl,eqToHom_refl,Category.comp_id,hom_id]
      cases a <;> exact (show (hom g ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ hom g by simp)
    · simp [off t g])
  (pentagon := pent)
  (triangle := by
    rintro ⟨a,X,h⟩ ⟨b,Y,k⟩
    apply ext
    rw [hom_comp,hom_assoc,hom_map _ _ rfl (Bool.false_xor b),hom_map _ _ (Bool.xor_false a) rfl,
      hom_id,hom_id]
    cases a <;> cases b <;> simp only [eqToHom_refl,Category.comp_id]
    all_goals first
    | exact (show (α_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y by simp)
    | exact (show f ◁ (α_ X (𝟙_ C) Y).hom ≫ f ◁ (𝟙 X ⊗ₘ (λ_ Y).hom) =
        f ◁ ((ρ_ X).hom ⊗ₘ 𝟙 Y) by rw [← whiskerLeft_comp]; simp))
end Piece
end CatLib.Fermionic.Zest
