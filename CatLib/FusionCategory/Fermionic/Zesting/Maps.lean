/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:24:25 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Piece

/-! # Tensoring maps in equal and distinct parities -/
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


theorem hom_map {X Y U V : P} (g : X ⟶ U) (k : Y ⟶ V)
    (a : X.odd = U.odd) (b : Y.odd = V.odd) :
    hom (g ⊗ₘ k) = pair f X.odd Y.odd (hom g) (hom k) ≫
      eqToHom (congrArg₂ (fun i j => tensor f i j U.obj V.obj) a b) := by
  change hom (map _ _) = _
  rw [map,dite_eq_left a,dite_eq_left b]
  rfl

theorem on {a b : Bool} {X Y U V : C} {p q r s}
    (g : (⟨a,X,p⟩ : P) ⟶ ⟨a,U,r⟩) (k : (⟨b,Y,q⟩ : P) ⟶ ⟨b,V,s⟩) :
    hom (g ⊗ₘ k) = pair f a b (hom g) (hom k) := by
  rw [hom_map g k rfl rfl,eqToHom_refl,Category.comp_id]

@[simp] theorem zero_pair {X U Y V : P} (g : Y ⟶ V) : (0 : X ⟶ U) ⊗ₘ g = 0 := by
  change map _ _ = _
  unfold map
  split
  · split
    · apply ext
      rw [hom_zero]
      change pair f X.odd Y.odd (0 : X.obj ⟶ U.obj) (hom g) ≫ _ = _
      have h : pair f X.odd Y.odd (0 : X.obj ⟶ U.obj) (hom g) = 0 := by
        cases X.odd <;> cases Y.odd <;> simp [pair]
      rw [h,zero_comp]
      rfl
    · rfl
  · rfl

@[simp] theorem pair_zero {X U Y V : P} (g : X ⟶ U) : g ⊗ₘ (0 : Y ⟶ V) = 0 := by
  change map _ _ = _
  unfold map
  split
  · split
    · apply ext
      rw [hom_zero]
      change pair f X.odd Y.odd (hom g) (0 : Y.obj ⟶ V.obj) ≫ _ = _
      have h : pair f X.odd Y.odd (hom g) (0 : Y.obj ⟶ V.obj) = 0 := by
        cases X.odd <;> cases Y.odd <;> simp [pair]
      rw [h,zero_comp]
      rfl
    · rfl
  · rfl

theorem pair_comp {X Y Z U V W : P} (a : X ⟶ Y) (b : U ⟶ V) (c : Y ⟶ Z) (d : V ⟶ W) :
    (a ⊗ₘ b) ≫ (c ⊗ₘ d) = (a ≫ c) ⊗ₘ (b ≫ d) := by
  by_cases h : X.odd = Y.odd
  · by_cases k : U.odd = V.odd
    · by_cases l : Y.odd = Z.odd
      · by_cases m : V.odd = W.odd
        · obtain ⟨i,X,p⟩ := X
          obtain ⟨j,Y,q⟩ := Y
          obtain ⟨r,Z,s⟩ := Z
          obtain ⟨t,U,u⟩ := U
          obtain ⟨v,V,w⟩ := V
          obtain ⟨x,W,y⟩ := W
          dsimp only at h k l m
          subst j r v x
          apply ext
          rw [hom_comp,on,on,on,hom_comp,hom_comp]
          cases i <;> cases t <;> simp only [pair,← whiskerLeft_comp,tensorHom_comp_tensorHom]
        · simp [off m d]
      · simp [off l c]
    · simp [off k b]
  · simp [off h a]

end Piece
end CatLib.Fermionic.Zest
