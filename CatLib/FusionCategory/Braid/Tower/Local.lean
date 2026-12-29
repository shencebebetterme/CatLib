/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:41:27 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Skein
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Local relations in a braid tower -/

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


theorem last_comp (Y : C) (f h : X ⊗ X ⟶ X ⊗ X) :
    last Y (f ≫ h) = last Y f ≫ last Y h := by
  simp only [last,whiskerLeft_comp,assoc,Iso.inv_hom_id_assoc]

theorem last_id (Y X : C) : last Y (𝟙 (X ⊗ X)) = 𝟙 _ := by
  simp [last]

theorem last_smul (Y : C) (c : ℂ) (f : X ⊗ X ⟶ X ⊗ X) :
    last Y (c • f) = c • last Y f := by
  simp only [last,whiskerLeft_smul,Linear.comp_smul,Linear.smul_comp]

theorem last_add (Y : C) (f h : X ⊗ X ⟶ X ⊗ X) :
    last Y (f + h) = last Y f + last Y h := by
  simp only [last,whiskerLeft_add,Preadditive.comp_add,Preadditive.add_comp]

theorem last_natural (a : Y ⟶ Z) (f : X ⊗ X ⟶ X ⊗ X) :
    (a ▷ X) ▷ X ≫ last Z f = last Y f ≫ (a ▷ X) ▷ X := by
  unfold last
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,associator_inv_naturality_left]
  simp only [assoc]

private def pack (Y X : C) : ((Y ⊗ X) ⊗ X) ⊗ X ≅ Y ⊗ ((X ⊗ X) ⊗ X) :=
  whiskerRightIso (α_ Y X X) X ≪≫ α_ Y (X ⊗ X) X

private theorem pack_last (Y : C) (f : X ⊗ X ⟶ X ⊗ X) :
    last (Y ⊗ X) f ≫ (pack Y X).hom = (pack Y X).hom ≫ Y ◁ last X f := by
  simp only [last,pack,Iso.trans_hom,whiskerRightIso_hom,whiskerLeft_comp]
  monoidal

private theorem pack_first (Y : C) (f : X ⊗ X ⟶ X ⊗ X) :
    (last Y f) ▷ X ≫ (pack Y X).hom = (pack Y X).hom ≫ Y ◁ (f ▷ X) := by
  simp only [last,pack,Iso.trans_hom,whiskerRightIso_hom,comp_whiskerRight]
  monoidal

namespace LocalRule
variable [Simple X] (s : LocalRule p X σ)

theorem quad (Y : C) : s.g Y ≫ s.g Y =
    σ.constant • 𝟙 _ + p.linear • s.g Y + p.vacuum • s.e Y := by
  have h := congrArg (fun f => last Y f) s.square
  simp only [last_comp,last_add,last_smul,last_id] at h
  exact h

theorem unit_cross (Y : C) : p.twist • (s.e Y ≫ s.g Y) = s.e Y := by
  have h := congrArg (fun f => last Y f) s.eigen
  simp only [last_comp,last_smul] at h
  exact h

theorem reduce (Y : C) : s.g Y ≫ s.g Y - σ.constant • 𝟙 _ - p.linear • s.g Y = p.vacuum • s.e Y := by
  rw [s.quad]
  abel

theorem move {a : (Y ⊗ X) ⊗ X ⟶ (Z ⊗ X) ⊗ X}
    (h : s.g Y ≫ a = a ≫ s.g Z) : s.e Y ≫ a = a ≫ s.e Z := by
  apply smul_right_injective _ s.active
  dsimp only
  rw [← Linear.smul_comp,← Linear.comp_smul,← s.reduce,← s.reduce]
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,
    id_comp,comp_id,assoc,h]
  rw [← assoc,h,assoc]

theorem cross_unit (Y : C) : s.g Y ≫ s.e Y = s.e Y ≫ s.g Y :=
  (s.move (a:=s.g Y) rfl).symm

theorem double_unit (Y : C) : s.e Y ≫ s.e Y = s.e Y := by
  cases σ
  case hecke => simp [e,last,Shape.cut]
  rw [e,← last_comp,Shape.cut,projector,assoc,s.unit.retract_assoc]

/-- The inverse is a polynomial in the generator, even without a
braiding on the ambient category. -/
def inverse (Y : C) :=
  σ.constant⁻¹ • (s.g Y - p.linear • 𝟙 _ - (p.vacuum * p.twist) • s.e Y)

theorem inverse_g (Y : C) : s.inverse Y ≫ s.g Y = 𝟙 _ := by
  unfold inverse
  rw [Linear.smul_comp,Preadditive.sub_comp,Preadditive.sub_comp,Linear.smul_comp,id_comp,
    Linear.smul_comp,mul_smul,s.unit_cross,s.quad,show ∀ a b c :
      ((Y ⊗ X) ⊗ X ⟶ (Y ⊗ X) ⊗ X), a+b+c-b-c=a from fun a b c => by abel,
    inv_smul_smul₀ σ.constant_ne]

theorem local_sandwich (Y : C) :
    s.e (Y ⊗ X) ≫ (s.g Y) ▷ X ≫ s.e (Y ⊗ X) = (p.twist / p.dim) • s.e (Y ⊗ X) := by
  change s.e (Y ⊗ X) ≫ (last Y s.operator) ▷ X ≫ s.e (Y ⊗ X) = _
  apply (cancel_mono (pack Y X).hom).mp
  have h := s.sandwich
  unfold e at *
  rw [assoc,assoc,pack_last,← assoc _ (pack Y X).hom,pack_first,assoc,← assoc _ (pack Y X).hom,
    pack_last,assoc,← whiskerLeft_comp,← whiskerLeft_comp,h,whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,pack_last]

/-- Naturality of placement carries the degree-three braid relation
to a triple with any left tensor factor. -/
theorem braid :
    s.g (Y ⊗ X) ≫ s.g Y ▷ X ≫ s.g (Y ⊗ X) = s.g Y ▷ X ≫ s.g (Y ⊗ X) ≫ s.g Y ▷ X := by
  apply (cancel_mono (pack Y X).hom).mp
  simp only [g,assoc,pack_last,pack_first,← assoc _ (pack Y X).hom]
  simp only [← whiskerLeft_comp,s.yangBaxter]

end LocalRule
end CatLib.BraidTower
