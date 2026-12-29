/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:42:22 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Local

/-! # Reducing a pair of last crossings to a single last crossing -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

namespace LocalRule
variable [Simple X] (s : LocalRule p X σ)
local notation "G" => s.g (Y ⊗ X)
local notation "H" => (s.g Y) ▷ X
local notation "E" => s.e (Y ⊗ X)
local notation "D" => (s.e Y) ▷ X
local notation "J" => s.inverse Y ▷ X

theorem inverse_first : J ≫ H = 𝟙 _ := by
  rw [← comp_whiskerRight,s.inverse_g,id_whiskerRight]

theorem right_slide : E ≫ H ≫ G = H ≫ G ≫ D := by
  apply smul_right_injective _ s.active
  dsimp only
  rw [← Linear.smul_comp,← s.reduce,← Linear.comp_smul,← Linear.comp_smul,
    ← smul_whiskerRight,← s.reduce]
  have sub' (a b : (Y ⊗ X) ⊗ X ⟶ (Y ⊗ X) ⊗ X) :
      (a - b) ▷ X = a ▷ X - b ▷ X := (tensorRight X).map_sub
  simp only [sub',comp_whiskerRight,id_whiskerRight,smul_whiskerRight,Preadditive.sub_comp,
    Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,id_comp,comp_id,assoc,s.braid]
  rw [reassoc_of% s.braid]

theorem left_slide : G ≫ H ≫ E = D ≫ G ≫ H := by
  apply smul_right_injective _ s.active
  dsimp only
  rw [← Linear.comp_smul,← Linear.comp_smul,← s.reduce,← Linear.smul_comp,
    ← smul_whiskerRight,← s.reduce]
  have sub (a b : (Y ⊗ X) ⊗ X ⟶ (Y ⊗ X) ⊗ X) :
      (a - b) ▷ X = a ▷ X - b ▷ X := (tensorRight X).map_sub
  simp only [sub,comp_whiskerRight,id_whiskerRight,smul_whiskerRight,Preadditive.sub_comp,
    Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,id_comp,comp_id,assoc,← s.braid]
  rw [reassoc_of% (s.braid (Y:=Y)).symm]

theorem slide : G ≫ D = J ≫ E ≫ H ≫ G := by
  rw [s.right_slide,← assoc,s.inverse_first,id_comp]

theorem slide_e : G ≫ D ≫ E = p.dim⁻¹ • (J ≫ E) := by
  rw [← assoc,s.slide,assoc,assoc,assoc,s.cross_unit,← assoc H,← assoc E,
    s.local_sandwich,Linear.smul_comp,div_eq_inv_mul,mul_smul,s.unit_cross,
    Linear.comp_smul]

theorem slide_g : G ≫ D ≫ G =
    σ.constant • (J ≫ E ≫ H) + p.linear • (G ≫ D) + (p.vacuum * (p.twist / p.dim)) • (J ≫ E) := by
  have q : G ≫ G = _ := s.quad (Y ⊗ X)
  rw [← assoc,s.slide,assoc,assoc,assoc,q]
  simp only [Preadditive.comp_add,Linear.comp_smul,comp_id,s.local_sandwich,smul_smul]

end LocalRule
end CatLib.BraidTower
