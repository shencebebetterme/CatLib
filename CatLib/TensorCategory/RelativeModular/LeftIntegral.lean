/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:24:42 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.ReverseHopf

/-! # Comparing the left and right integral presentations -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

open MonoidalOpposite BraidedCategory Augmented
open scoped HopfObj
variable [BraidedCategory C] {H : C} [HopfObj H]

def leftFunction (χ : Mon.mk H ⟶ Mon.trivial C) : Mon.mk (mop H) ⟶ Mon.trivial Cᴹᵒᵖ :=
  Mon.Hom.mk' (𝒮[H] ≫ χ.hom).mop (by
    apply Quiver.Hom.unmop_inj
    change η[H] ≫ 𝒮[H] ≫ χ.hom = 𝟙 _
    rw [HopfObj.one_antipode_assoc]
    exact IsMonHom.one_hom χ.hom) (by
    apply Quiver.Hom.unmop_inj
    change μ[H] ≫ 𝒮[H] ≫ χ.hom =
      ((𝒮[H] ≫ χ.hom) ⊗ₘ (𝒮[H] ≫ χ.hom)) ≫ (ρ_ (𝟙_ C)).hom
    rw [← assoc,HopfObj.mul_antipode,assoc,assoc,IsMonHom.mul_hom,← braiding_naturality_assoc,
      tensorHom_comp_tensorHom_assoc]
    congr 1
    change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ _).hom = _
    rw [braiding_leftUnitor])

theorem reverse_invariant [IsIso 𝒮[H]] {X : C} (t : X ⟶ H) :
    Invariant (leftData H).augmentation t.mop ↔
      Invariant (braided H).augmentation (t ≫ 𝒮[H]) := by
  rw [Invariant,← Quiver.Hom.unmop_inj.eq_iff]
  change H ◁ t ≫ μ[H] = ε[H] ▷ X ≫ (λ_ X).hom ≫ t ↔
    (t ≫ 𝒮[H]) ▷ H ≫ μ[H] = X ◁ ε[H] ≫ (ρ_ X).hom ≫ t ≫ 𝒮[H]
  rw [← cancel_mono 𝒮[H],← cancel_epi ((β_ H X).hom ≫ X ◁ 𝒮[H])]
  simp only [assoc,HopfObj.mul_antipode]
  rw [MonoidalCategory.tensorHom_def',assoc,← whiskerLeft_comp_assoc,← tensorHom_def'_assoc,
    braiding_naturality_assoc,tensorHom_def',assoc,← whiskerLeft_comp_assoc,
    HopfObj.antipode_counit,← braiding_naturality_left_assoc ε[H] X,braiding_rightUnitor_assoc]

variable {I : C} (d : Integral (braided H).augmentation I)

def leftIntegral [IsIso 𝒮[H]] : Integral (leftData H).augmentation (mop I) where
  ι := (d.ι ≫ inv 𝒮[H]).mop
  mono := by
    constructor
    intro X f g w
    apply Quiver.Hom.unmop_inj
    apply (cancel_mono (d.ι ≫ inv 𝒮[H])).mp
    exact congrArg Quiver.Hom.unmop w
  invariant := by
    rw [reverse_invariant,assoc,IsIso.inv_hom_id,comp_id]
    exact d.invariant
  lift {X} t h := by
    obtain ⟨f,hf⟩ := d.lift (t.unmop ≫ 𝒮[H]) ((reverse_invariant t.unmop).mp h)
    refine ⟨f.mop,Quiver.Hom.unmop_inj ?_⟩
    change f ≫ d.ι ≫ inv 𝒮[H] = t.unmop
    rw [← assoc,hf,assoc,IsIso.hom_inv_id,comp_id]

theorem left_character [IsIso 𝒮[H]] {χ : Mon.mk H ⟶ Mon.trivial C}
    (w : d.Character χ) : (leftIntegral d).Character (leftFunction χ) := by
  apply Quiver.Hom.unmop_inj
  change (d.ι ≫ inv 𝒮[H]) ▷ H ≫ μ[H] =
    I ◁ (𝒮[H] ≫ χ.hom) ≫ (ρ_ I).hom ≫ d.ι ≫ inv 𝒮[H]
  apply (cancel_mono 𝒮[H]).mp
  simp only [assoc,IsIso.inv_hom_id,comp_id,HopfObj.mul_antipode]
  rw [MonoidalCategory.tensorHom_def,assoc,← comp_whiskerRight_assoc,
    assoc,IsIso.inv_hom_id,comp_id,← tensorHom_def_assoc,braiding_naturality_assoc,
    MonoidalCategory.tensorHom_def,assoc,w,← comp_whiskerRight_assoc,
    ← braiding_naturality_right_assoc]
  change _ ≫ (β_ I (𝟙_ C)).hom ≫ (λ_ I).hom ≫ d.ι = _
  rw [braiding_leftUnitor_assoc]

end CatLib.CentralHopf
