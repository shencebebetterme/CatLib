/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:11:22 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ChannelBasis
public import CatLib.Models.WZW.ExceptionalFour.Annulus

/-! # The six intermediate channels of the G₂ vector at ρ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

abbrev Y := X rho
abbrev W := V ⊗ V ⊗ Y
abbrev C := BraidedOperator.cross V V Y

theorem target_bijective : Function.Bijective target := by
  unfold Function.Bijective Function.Surjective Function.Injective
  decide +kernel

theorem nb_injective : Function.Injective nb := by
  unfold Function.Injective
  decide +kernel

theorem adj_rho : ∀ a, Adj rho a ↔ ∃ i, nb i = a := by decide +kernel

theorem adj_nb (i : Path) : Adj rho (nb i) := (adj_rho _).mpr ⟨i,rfl⟩
def part (i : Path) := channel (adj_nb i)
def P (i : Path) := proj (part i)

theorem P_sum : ∑ i, P i = 𝟙 (V ⊗ Y) := by
  apply simple_ext
  intro a f
  by_cases e : Adj rho a
  · obtain ⟨j,rfl⟩ := (adj_rho _).mp e
    simp [Preadditive.comp_sum, P, through _ (adj_nb _), nb_injective.eq_iff]
  · rw [path_zero e f, zero_comp, zero_comp]

@[reassoc] theorem P_mul (i j : Path) : P i ≫ P j = if i = j then P i else 0 := by
  change ((part i).r ≫ (part i).i) ≫ P j = _
  rw [Category.assoc]
  simp only [P, through _ (adj_nb _), nb_injective.eq_iff]
  split <;> simp [proj]


def p (i : Path) := V ◁ P i

theorem sum_p : ∑ i, p i = 𝟙 W := by
  unfold p
  rw [← whiskerLeft_sum, P_sum, whiskerLeft_id]

@[reassoc] theorem p_mul (i j : Path) : p i ≫ p j = if i = j then p i else 0 := by
  rw [p, p, ← whiskerLeft_comp, P_mul]
  split <;> simp

def attach (f : V ⊗ V ⟶ V ⊗ V) : W ⟶ W :=
  (α_ V V Y).inv ≫ f ▷ Y ≫ (α_ V V Y).hom

def E0 := attach (proj vacuum)
def E1 := attach (proj middle)

theorem attach_comp (f g : V ⊗ V ⟶ V ⊗ V) :
    attach f ≫ attach g = attach (f ≫ g) := by
  simp [attach]

def unitIso : X empty ≅ 𝟙_ S := by rw [X, labels_empty]; exact fusionUnitClassRepIso ℂ

def start : Retract Y W where
  i := (λ_ Y).inv ≫ unitIso.inv ▷ Y ≫ vacuum.i ▷ Y ≫ (α_ V V Y).hom
  r := (α_ V V Y).inv ≫ vacuum.r ▷ Y ≫ unitIso.hom ▷ Y ≫ (λ_ Y).hom
  retract := by
    simp only [assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Retract.retract_assoc,
      id_whiskerRight, id_comp, Iso.inv_hom_id]

theorem start_proj : start.r ≫ start.i = E0 := by
  simp only [start,E0,attach,proj,assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc]

def mid : Retract (V ⊗ Y) W where
  i := middle.i ▷ Y ≫ (α_ V V Y).hom
  r := (α_ V V Y).inv ≫ middle.r ▷ Y
  retract := by
    simp only [assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,Retract.retract,id_whiskerRight]

theorem mid_proj : mid.r ≫ mid.i = E1 := by simp [mid,E1,attach,proj]

end CatLib.WZW.ExceptionalFour
