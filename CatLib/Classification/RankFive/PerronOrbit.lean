/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:11:10 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticRow
public import CatLib.FusionCategory.Sphericalization.DimensionFieldLift

/-! # Perron rows and their common field

The choice of complex lifts of the dimension-field automorphisms does
not affect the ordinary rows. This gives the ordinary unit column of the
quartic case in Palcoux, *Grothendieck rings of complex fusion categories,
rank 5*, §§6.3 and 14.1 (pp. 11 and 27).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 4)
    (σ : (dimensionField C ≃ₐ[ℚ] dimensionField C) → (ℂ ≃ₐ[ℚ] ℂ))
    (hext : ∀ g (x : dimensionField C), σ g x = (g x : ℂ))

include rank irr σ hext

theorem perron_codegree_injective : Function.Injective (fun g : G => σ g D) := by
  intro g h eq
  have ar (x : ℂ) (hx : x ∈ IntermediateField.adjoin ℚ ({D} : Set ℂ)) :
      σ g x = σ h x := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain rfl : x = D := hx; exact eq
    | algebraMap x => rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add x y _ _ a b => rw [map_add, map_add, a, b]
    | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
    | inv x _ a => rw [map_inv₀, map_inv₀, a]
  ext x
  exact (hext g x).symm.trans
    ((ar _ (by rw [← perron_field rank irr]; exact x.prop)).trans (hext h x))

theorem perron_lift_injective :
    Function.Injective (fun g : G => (σ g).toRingHom.comp d) := by
  intro g h eq
  have t := congrArg dualCodegree eq
  change dualCodegree ((σ g).toRingHom.comp d) = dualCodegree ((σ h).toRingHom.comp d) at t
  rw [dualCodegree_comp, fp_codegree, dualCodegree_comp, fp_codegree] at t
  exact perron_codegree_injective rank irr σ hext t

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
    (χ : GrothendieckRing C →+* ℂ)
    (fixed : ∀ τ : ℂ ≃ₐ[ℚ] ℂ, τ.toRingHom.comp χ = χ)

include deg χ fixed

theorem quartic_distinct (g : G) : (σ g).toRingHom.comp d ≠ χ := by
  intro eq
  have all (a : G) : (σ a).toRingHom.comp d = χ := by
    rw [← fixed ((σ g).symm.trans (σ a)), ← eq]
    ext x
    exact congrArg (σ a) ((σ g).symm_apply_apply _).symm
  have unique : Subsingleton G := ⟨fun a b => perron_lift_injective rank irr σ hext
    ((all a).trans (all b).symm)⟩
  have t : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => unique.elim a b)
  rw [dimensionField_card C, deg] at t
  omega

theorem quartic_unit_column (i : SimpleClass C) :
    (∑ g : G, σ g (fusionFPDim ℂ i.rep : ℂ) / σ g D) +
      χ (GrothendieckRing.of i.rep) / dualCodegree χ =
        if i = o then 1 else 0 := by
  let ψ : Option G → R
    | none => χ
    | some g => (σ g).toRingHom.comp d
  have inj : Function.Injective ψ := by
    rintro (_ | g) (_ | k) eq
    · rfl
    · exact False.elim (quartic_distinct rank irr deg σ hext χ fixed k eq.symm)
    · exact False.elim (quartic_distinct rank irr deg σ hext χ fixed g eq)
    · exact congrArg some (perron_lift_injective rank irr σ hext eq)
  have full : Fintype.card (Option G) = Fintype.card I := by
    rw [Fintype.card_option, dimensionField_card C, deg, rank]
  have col := full_unit_column ψ inj full i
  rw [Fintype.sum_option, add_comm] at col
  rw [← col]
  refine congrArg (· + _) (sum_congr rfl fun g _ => ?_)
  dsimp only [ψ]
  rw [dualCodegree_comp, fp_codegree, RingHom.comp_apply, RingHom.comp_apply,
    fusionFPCharacter_of]
  rfl

theorem quartic_mass :
    (∑ g : G, (σ g D)⁻¹) = 1 - (dualCodegree χ)⁻¹ := by
  have t := quartic_unit_column rank irr deg σ hext χ fixed o
  have u : fusionFPDim ℂ (o).rep = 1 := by
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit]
  rw [eq_sub_iff_add_eq]
  simpa only [u, Complex.ofReal_one, map_one, one_div, row_unit, ite_true] using t

end CatLib.RankFive
