/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:05:54 +08:00
-/
module

public import CatLib.TwoCategory.Semisimple
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Fully faithful inclusions of corners by split bicategorical adjunctions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory Bicategory TwoCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {B : Type*} [Bicategory B] {S X Y Z : B}


/-- The inclusion of one direct summand and its right adjoint. -/
structure Point (X S : B) where
  i : X ⟶ S
  p : S ⟶ X
  a : Bicategory.Adjunction i p
  [unitIso : IsIso a.unit]

attribute [instance] Point.unitIso

namespace Point
variable (x : Point X S) (y : Point Y S)

theorem pre (f g : X ⟶ Z) : Function.Bijective (fun t : f ⟶ g => x.p ◁ t) := by
  let e := (λ_ g).symm ≪≫ asIso x.a.unit ▷ᵢ g ≪≫ α_ _ _ _
  let u := (Iso.homCongr (Iso.refl f) e).trans x.a.homEquiv₁
  suffices (fun t : f ⟶ g => x.p ◁ t) = ⇑u by rw [this]; exact u.bijective
  funext t
  apply x.a.homEquiv₁.symm.injective
  simp only [u, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply,
    Bicategory.Adjunction.homEquiv₁_symm_apply, e, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_inv, whiskerRightIso_hom, asIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (x.a.unit ▷ f ≫ (x.i ≫ x.p) ◁ t) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

theorem post (f g : Z ⟶ X) : Function.Bijective (fun t : f ⟶ g => t ▷ x.i) := by
  let e := (ρ_ g).symm ≪≫ g ◁ᵢ asIso x.a.unit ≪≫ (α_ _ _ _).symm
  let u := (Iso.homCongr (Iso.refl f) e).trans x.a.homEquiv₂.symm
  suffices (fun t : f ⟶ g => t ▷ x.i) = ⇑u by rw [this]; exact u.bijective
  funext t
  apply x.a.homEquiv₂.injective
  simp only [u, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
    Bicategory.Adjunction.homEquiv₂_apply, e, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_inv, whiskerLeftIso_hom, asIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ◁ x.a.unit ≫ t ▷ (x.i ≫ x.p)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

def embed : (X ⟶ Y) ⥤ (S ⟶ S) := precomp Y x.p ⋙ postcomp S y.i

theorem bijective (f g : X ⟶ Y) :
    Function.Bijective ((x.embed y).map : (f ⟶ g) → _) :=
  (y.post (x.p ≫ f) (x.p ≫ g)).comp (x.pre f g)

instance : (x.embed y).Full where
  map_surjective {f g} := (x.bijective y f g).2

instance : (x.embed y).Faithful where
  map_injective {f g} := (x.bijective y f g).1

instance [∀ a b : B, Preadditive (a ⟶ b)] [LocallyAdditive B] :
    (x.embed y).Additive := by unfold embed; infer_instance

instance [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)]
    [LocallyLinear ℂ B] : (x.embed y).Linear ℂ := by unfold embed; infer_instance

end Point
end CatLib.Frobenius.Linking
