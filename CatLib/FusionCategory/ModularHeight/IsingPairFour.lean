/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:14:19 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairProduct

/-! # Four simple labels detected by a twist spectrum and a split pair -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def fourTwist : Fin 4 → ℂ := ![1,Ising.ζ ^ 2,-1,Ising.ζ ^ 2]

theorem fourth_twist : (Ising.ζ ^ 2) ^ 4 = -1 := by
  rw [← pow_mul, show 2 * 4 = 8 from rfl, Ising.ζ_pow_eight]

theorem twist_not_one : Ising.ζ ^ 2 ≠ 1 := by
  intro h
  have t := fourth_twist
  rw [h] at t
  norm_num at t

theorem twist_not_neg : Ising.ζ ^ 2 ≠ -1 := by
  intro h
  have t := fourth_twist
  rw [h] at t
  norm_num at t

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

theorem four_labels (r : RibbonStructure C) (dim : fusionGlobalFPDim (C := C) ℂ = 4)
    (a b c d : SimpleClass C) (ne : b ≠ d)
    (ha : r.θ.hom.app a.rep = (1 : ℂ) • 𝟙 a.rep)
    (hb : r.θ.hom.app b.rep = Ising.ζ ^ 2 • 𝟙 b.rep)
    (hc : r.θ.hom.app c.rep = (-1 : ℂ) • 𝟙 c.rep)
    (hd : r.θ.hom.app d.rep = Ising.ζ ^ 2 • 𝟙 d.rep) :
    IsPointedTensorCategory (C := C) ∧
    ∃ e : Fin 4 ≃ SimpleClass C, (∀ i, e i = ![a,b,c,d] i) ∧
      ∀ i, r.θ.hom.app (e i).rep = fourTwist i • 𝟙 (e i).rep := by
  let := SimpleClass.fintype ℂ C
  let f : Fin 4 → SimpleClass C := ![a,b,c,d]
  have eq (i : Fin 4) : r.θ.hom.app (f i).rep = fourTwist i • 𝟙 (f i).rep := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have inj : Function.Injective f := by
    intro i j hij
    have h := eq i
    rw [hij] at h
    have q := smul_left_injective ℂ (id_nonzero (f j).rep) (h.symm.trans (eq j))
    have q₁ := twist_not_one
    have q₂ := twist_not_neg
    have q₃ : (1 : ℂ) ≠ -1 := by norm_num
    fin_cases i <;> fin_cases j <;> simp [f,fourTwist] at q hij ⊢ <;> grind
  have card : Fintype.card (SimpleClass C) = 4 := by
    have le := rank_le_globalFPDim (C := C) ℂ
    rw [dim] at le
    exact Nat.le_antisymm (by exact_mod_cast le) (by simpa using Fintype.card_le_of_injective f inj)
  refine ⟨(pointed_iff_globalFPDim_eq_rank ℂ).mpr (by rw [dim, card]; norm_num),
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by rw [card,Fintype.card_fin]⟩), fun _ => rfl, eq⟩

end CatLib.ModularHeight
