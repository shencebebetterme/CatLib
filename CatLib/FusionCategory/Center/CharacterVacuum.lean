/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:30:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterSquare
public import CatLib.FusionCategory.Center.PositiveTransport
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # A one-dimensional character picks a single copy in the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing ModularDimension
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C := C)
local notation "D" => fusionGlobalFPDim (C := C) ℂ
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (χ : GrothendieckRing C →+* ℂ) (b : SimpleClass (Center C))
    (row : χ.comp forgetRingHom = hopfLinkCharacter r b)
local notation "S" => centerNormalizedS p r
local notation "u" => fusionUnitClass (C := Center C) ℂ
set_option quotPrecheck false
local notation "g" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
set_option backward.isDefEq.respectTransparency false

include row in
theorem row_value (j : L) :
    S u b * χ (of j.rep.1) = S b j := by
  have h := DFunLike.congr_fun row (of j.rep)
  rw [RingHom.comp_apply,forgetRingHom_of,hopfLinkCharacter_simple] at h
  simp only [h,vacuum_entry,ribbonTrace_id_eq_ribbonSimpleDimension]
  change _ = r.sMatrix ℂ b j / g
  have nz := ribbonSimpleDimension_ne_zero r b
  field_simp

include hs ht row

theorem row_vacuum :
    S u b * χ (V) = (vacuum b : ℂ) := by
  have e : χ (V) = ∑ j : L, (vacuum j : ℂ) * χ (of j.rep.1) := by
    have h : (χ.comp forgetRingHom) (of (centralInductionObj ℂ (𝟙_ C))) = χ (V) := by
      rw [RingHom.comp_apply,forgetRingHom_of]; rfl
    rw [← h,of_eq_sum_simples ℂ]
    simp only [map_sum,map_mul,map_natCast,RingHom.comp_apply,forgetRingHom_of,zsmul_eq_mul,vacuum_induction, Int.cast_natCast]
  rw [e,Finset.mul_sum,← s_fixed p hs r ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← row_value p r χ b row j]
  ring

theorem row_multiplicity : vacuum b = 1 := by
  have h := congrArg (fun M : Matrix L L ℂ => M b b)
    (mul_eq_one_comm.mp (centerNormalizedS_unitary p hs r ht))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply_eq] at h
  have q : χ (V) ^ 2 = ∑ j : L, χ (of j.rep.1) * conj (χ (of j.rep.1)) := by
    rw [← character_square,character_average]
    simp only [RingHom.comp_apply,forgetRingHom_of]
  have re : conj (χ (V)) = χ (V) := by rw [character_average_real,Complex.conj_ofReal]
  have one : (vacuum b : ℂ) * conj (vacuum b : ℂ) = 1 := by
    rw [← row_vacuum p hs r ht χ b row,map_mul,re,mul_mul_mul_comm,← sq,q,Finset.mul_sum,← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← row_value p r χ b row j,map_mul]
    ring
  rw [map_natCast] at one
  have eq : vacuum b * vacuum b = 1 := by exact_mod_cast one
  exact Nat.eq_one_of_dvd_one ⟨_,eq.symm⟩

theorem row_codegree :
    χ (V) * ribbonSimpleDimension r b = g := by
  have h := row_vacuum p hs r ht χ b row
  simp only [row_multiplicity p hs r ht χ b row,Nat.cast_one,vacuum_entry,
    ribbonTrace_id_eq_ribbonSimpleDimension] at h
  rw [div_mul_eq_mul_div,
    div_eq_iff (sphericalGlobalDimension_ne_zero p hs),one_mul,mul_comm] at h
  exact h

end CatLib.FusionCenter.Restriction
