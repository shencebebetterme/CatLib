/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:07:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingPoint

/-! # The oplax tensor structure on an endomorphism corner -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory Bicategory TwoCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {B : Type*} [Bicategory B] {S X Y Z : B}


namespace Point
variable (x : Point X S) (y : Point Y S) (z : Point Z S)

def split (f : X ⟶ Y) (g : Y ⟶ Z) :
    (x.embed z).obj (f ≫ g) ⟶ (x.embed y).obj f ≫ (y.embed z).obj g :=
  𝟙 ((x.p ≫ f ≫ g) ≫ z.i) ⊗≫ (x.p ≫ f) ◁ y.a.unit ▷ (g ≫ z.i) ⊗≫
    𝟙 (((x.p ≫ f) ≫ y.i) ≫ (y.p ≫ g) ≫ z.i)

instance (f : X ⟶ Y) (g : Y ⟶ Z) : IsIso (x.split y z f g) := by
  exact (Iso.refl ((x.p ≫ f ≫ g) ≫ z.i) ≪⊗≫
    (x.p ≫ f) ◁ᵢ (asIso y.a.unit ▷ᵢ (g ≫ z.i)) ≪⊗≫
    Iso.refl (((x.p ≫ f) ≫ y.i) ≫ (y.p ≫ g) ≫ z.i)).isIso_hom

def counit : (x.embed x).obj (𝟙 X) ⟶ 𝟙 S :=
  (ρ_ x.p).hom ▷ x.i ≫ x.a.counit

local notation "F" => x.embed x
local notation "Δ" => x.split x x

theorem natural_left {f g : X ⟶ X} (t : f ⟶ g) (h : X ⟶ X) :
    Δ f h ≫ (F).map t ▷ (F).obj h = (F).map (t ▷ h) ≫ Δ g h := by
  dsimp only [split,embed,Functor.comp_obj,Functor.comp_map,precomp,postcomp]
  calc
    _ = 𝟙 _ ⊗≫ x.p ◁ (f ◁ x.a.unit ≫ t ▷ (x.i ≫ x.p)) ▷ (h ≫ x.i) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

theorem natural_right (h : X ⟶ X) {f g : X ⟶ X} (t : f ⟶ g) :
    Δ h f ≫ (F).obj h ◁ (F).map t = (F).map (h ◁ t) ≫ Δ h g := by
  dsimp only [split,embed,Functor.comp_obj,Functor.comp_map,precomp,postcomp]
  calc
    _ = 𝟙 _ ⊗≫ (x.p ≫ h) ◁ (x.a.unit ▷ f ≫ (x.i ≫ x.p) ◁ t) ▷ x.i ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

theorem assoc (f g h : X ⟶ X) :
    Δ (f ≫ g) h ≫ Δ f g ▷ (F).obj h ≫ (α_ _ _ _).hom =
      (F).map (α_ f g h).hom ≫ Δ f (g ≫ h) ≫ (F).obj f ◁ Δ g h := by
  dsimp only [split,embed,Functor.comp_obj,Functor.comp_map,precomp,postcomp]
  calc
    _ = 𝟙 _ ⊗≫ (x.p ≫ f) ◁
        ((𝟙 X ≫ g) ◁ x.a.unit ≫ (x.a.unit ▷ g) ▷ (x.i ≫ x.p)) ▷ (h ≫ x.i) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

theorem left (f : X ⟶ X) :
    (λ_ ((F).obj f)).inv = (F).map (λ_ f).inv ≫ Δ (𝟙 X) f ≫ x.counit ▷ (F).obj f := by
  dsimp only [split,counit,embed,Functor.comp_obj,Functor.comp_map,precomp,postcomp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ rightZigzag x.a.unit x.a.counit ▷ (f ≫ x.i) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [x.a.right_triangle]; bicategory

theorem right (f : X ⟶ X) :
    (ρ_ ((F).obj f)).inv = (F).map (ρ_ f).inv ≫ Δ f (𝟙 X) ≫ (F).obj f ◁ x.counit := by
  dsimp only [split,counit,embed,Functor.comp_obj,Functor.comp_map,precomp,postcomp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (x.p ≫ f) ◁ leftZigzag x.a.unit x.a.counit ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [x.a.left_triangle]; bicategory

instance oplax : (F).OplaxMonoidal where
  η := x.counit
  δ := Δ
  δ_natural_left := fun t h => x.natural_left t h
  δ_natural_right := fun h t => x.natural_right h t
  oplax_associativity := x.assoc
  oplax_left_unitality := x.left
  oplax_right_unitality := x.right

instance (f g : X ⟶ X) : IsIso (Functor.OplaxMonoidal.δ (F) f g) :=
  inferInstanceAs (IsIso (Δ f g))

end Point
end CatLib.Frobenius.Linking
