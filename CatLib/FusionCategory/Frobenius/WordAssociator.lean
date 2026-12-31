/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:46:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformTwistPlace

/-! # A natural candidate associator from a profinite word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

attribute [local instance] finite_end

variable (C κ) in
structure System where
  op : ∀ A B D : C, FreePair →* End ((A ⊗ B) ⊗ D)
  cont : ∀ A B D, PlaceContinuous κ.toRingHom (op A B D)
  discrete : ∀ A B D g, op A B D (incl _ g) = letters A B D g

theorem system_exists (h : Dominates X) (c : PlaceBounded κ.toRingHom (letters X X X)) :
    Nonempty (System C κ) := by
  choose op t d using fun A B D => extend_algebra _ (all_bounded h c A B D)
  exact ⟨⟨op,t,d⟩⟩

namespace System
variable (s : System C κ) (f : FreePair) (A B D : C)

theorem x :
    (s.op A B D first).asHom = (turn A B).hom ▷ D := by
  rw [first,s.discrete,letter_zero]

theorem y :
    (s.op A B D second).asHom = (α_ A B D).hom ≫ A ◁ (turn B D).hom ≫ (α_ A B D).inv := by
  rw [second,s.discrete,letter_one]

variable {A B D} in
@[reassoc]
theorem natural (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ Z) :
    (s.op A B D f).asHom ≫ ((a ⊗ₘ b) ⊗ₘ d) =
      ((a ⊗ₘ b) ⊗ₘ d) ≫ (s.op X Y Z f).asHom := by
  refine profinite_intertwines (s.cont _ _ _) (s.cont _ _ _) _ ?_ ?_ f
  · rw [first,s.discrete,s.discrete]; exact natural_letters _ _ _ _
  rw [second,s.discrete,s.discrete]; exact natural_letters _ _ _ _

def iso : ((A ⊗ B) ⊗ D) ≅ ((A ⊗ B) ⊗ D) where
  hom := (s.op A B D f).asHom
  inv := (s.op A B D f⁻¹).asHom
  hom_inv_id := by rw [← End.mul_asHom,← map_mul,inv_mul_cancel,map_one,End.one_asHom]
  inv_hom_id := by rw [← End.mul_asHom,← map_mul,mul_inv_cancel,map_one,End.one_asHom]

def assoc : ((A ⊗ B) ⊗ D) ≅ A ⊗ (B ⊗ D) := s.iso f A B D ≪≫ α_ A B D

variable {A B D} in
@[reassoc]
theorem assoc_natural (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ Z) :
    ((a ⊗ₘ b) ⊗ₘ d) ≫ (s.assoc f X Y Z).hom =
      (s.assoc f A B D).hom ≫ (a ⊗ₘ (b ⊗ₘ d)) := by
  simp only [assoc,iso,Iso.trans_hom,Category.assoc,← associator_naturality,natural_assoc]

theorem op_unit : (s.op A (𝟙_ C) D f).asHom = 𝟙 _ := by
  let t : FreePair →* End ((A ⊗ 𝟙_ C) ⊗ D) := 1
  have c : PlaceContinuous κ.toRingHom t := .const _
  have h : (s.op A (𝟙_ C) D f).asHom ≫ 𝟙 _ = 𝟙 _ ≫ (t f).asHom := by
    refine profinite_intertwines (s.cont _ _ _) c _ ?_ ?_ f
    · rw [s.x]
      simp [turn,t,braiding_tensorUnit_left,braiding_tensorUnit_right]
    rw [s.y]
    simp [turn,t,braiding_tensorUnit_left,braiding_tensorUnit_right]
  rwa [Category.comp_id,Category.id_comp] at h

theorem assoc_unit : (s.assoc f A (𝟙_ C) D).hom = (α_ A (𝟙_ C) D).hom := by
  simp only [assoc,iso,Iso.trans_hom,op_unit,Category.id_comp]

end System

end Cable


end CatLib.Frobenius.Growth
