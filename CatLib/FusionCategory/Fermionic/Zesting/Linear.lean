/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:27:19 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Braided

/-! # Bilinearity of the homogeneous tensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}
variable {L : C → Prop}

variable {hf : L f}
namespace Piece
local notation "P" => Piece hf


@[simp] theorem hom_add {X Y : P} (a b : X ⟶ Y) : hom (a + b) = hom a + hom b := rfl
@[simp] theorem hom_smul {X Y : P} (r : ℂ) (a : X ⟶ Y) : hom (r • a) = r • hom a := rfl

variable [Gluing L]

section
variable (X : Piece hf) {Y Z : Piece hf} (a b : Y ⟶ Z)

theorem left_add : X ◁ (a+b) = X ◁ a + X ◁ b := by
  by_cases e : Y.odd = Z.odd
  · apply ext
    simp only [← id_tensorHom,hom_map _ _ rfl e,hom_add,hom_id]
    suffices h : pair f X.odd Y.odd (𝟙 X.obj) (hom a + hom b) =
        pair f X.odd Y.odd (𝟙 X.obj) (hom a) + pair f X.odd Y.odd (𝟙 X.obj) (hom b) by
      rw [h,Preadditive.add_comp]
    cases X.odd <;> cases Y.odd <;> simp [pair]
  simp only [off e a,off e b,add_zero,← id_tensorHom,pair_zero]

theorem right_add : (a+b) ▷ X = a ▷ X + b ▷ X := by
  by_cases e : Y.odd = Z.odd
  · apply ext
    simp only [← tensorHom_id,hom_map _ _ e rfl,hom_add,hom_id]
    suffices h : pair f Y.odd X.odd (hom a + hom b) (𝟙 X.obj) =
        pair f Y.odd X.odd (hom a) (𝟙 X.obj) + pair f Y.odd X.odd (hom b) (𝟙 X.obj) by
      rw [h,Preadditive.add_comp]
    cases X.odd <;> cases Y.odd <;> simp [pair]
  simp only [off e a,off e b,add_zero,← tensorHom_id,zero_pair]

end

instance preadditive : MonoidalPreadditive P where
  whiskerLeft_zero := fun {_ _ _} => pair_zero _
  zero_whiskerRight := fun {_ _ _} => zero_pair _
  whiskerLeft_add := fun {_ _ _} => left_add _
  add_whiskerRight := fun {_ _ _} => right_add _

instance linear : MonoidalLinear ℂ P where
  whiskerLeft_smul X Y Z r a := by
    by_cases e : Y.odd = Z.odd
    · apply ext
      simp only [← id_tensorHom,hom_map _ _ rfl e,hom_smul,hom_id]
      suffices h : pair f X.odd Y.odd (𝟙 X.obj) (r • hom a) =
          r • pair f X.odd Y.odd (𝟙 X.obj) (hom a) by rw [h,Linear.smul_comp]
      cases X.odd <;> cases Y.odd <;> simp [pair]
    simp [off e a]
  smul_whiskerRight r Y Z a X := by
    by_cases e : Y.odd = Z.odd
    · apply ext
      simp only [← tensorHom_id,hom_map _ _ e rfl,hom_smul,hom_id]
      suffices h : pair f Y.odd X.odd (r • hom a) (𝟙 X.obj) =
          r • pair f Y.odd X.odd (hom a) (𝟙 X.obj) by rw [h,Linear.smul_comp]
      cases X.odd <;> cases Y.odd <;> simp [pair]
    simp [off e a]

end Piece
end CatLib.Fermionic.Zest
