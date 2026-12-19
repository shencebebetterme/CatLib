/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:34:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterVacuum
public import CatLib.FusionCategory.Center.GaloisModularRows
public import CatLib.FusionCategory.Center.TransferRepresentation

/-! # Descent of Hopf-link characters along central restriction -/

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

open InducedUnit

/-- An action on a line gives a ring character. -/
private theorem character_of_line {A W : Type*} [Ring A] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : A →+* Module.End ℂ W) (h : Module.finrank ℂ W = 1) :
    ∃ (χ : A →+* ℂ) (f : W), f ≠ 0 ∧ ∀ x, ρ x f = χ x • f := by
  obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℂ W by omega)
  choose d val using fun x => (finrank_eq_one_iff_of_nonzero' f nf).mp h (ρ x f)
  have inj {x y : ℂ} : x • f = y • f → x = y :=
    fun e => smul_left_injective ℂ nf e
  let χ : A →+* ℂ := {
    toFun := d
    map_one' := inj (by rw [val,map_one,one_smul]; rfl)
    map_zero' := inj (by rw [val,map_zero,zero_smul]; rfl)
    map_add' x y := inj (by rw [val,map_add,add_smul,val,val]; rfl)
    map_mul' x y := inj (by
      rw [val,map_mul,Module.End.mul_apply,← val y,map_smul,← val x,smul_smul,mul_comm]) }
  exact ⟨χ,f,nf,fun x => (val x).symm⟩

include ht in
theorem row_exists (m : vacuum b = 1) :
    ∃ ψ : K →+* ℂ, ψ.comp forgetRingHom = hopfLinkCharacter r b := by
  obtain ⟨ψ,f,nf,e⟩ := character_of_line (transferRepresentation p b.rep)
    ((vacuum_induction b).trans m)
  have t := transferCharacter_of_eigenline p ψ f nf (fun i => by
    rw [← transferRepresentation_of]; exact e _)
  refine ⟨ψ,?_⟩
  suffices (ψ.comp forgetRingHom).toIntLinearMap = (hopfLinkCharacter r b).toIntLinearMap from
    RingHom.ext fun x => LinearMap.congr_fun this x
  apply (simpleBasis ℂ).ext
  intro j
  rw [simpleBasis_apply]
  change ψ (forgetRingHom _) = hopfLinkCharacter r b _
  have nz := ribbonSimpleDimension_ne_zero r b
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht] at nz
  rw [forgetRingHom_of,hopfLinkCharacter_simple,sMatrix_eq_transfer_character p r ht t,
    centerDimension_eq_pivotalDimension p r ht,mul_div_cancel_right₀ _ nz]

include hs ht

theorem row_unique (m : vacuum b = 1) :
    ∃! ψ : K →+* ℂ, ψ.comp forgetRingHom = hopfLinkCharacter r b := by
  obtain ⟨ψ,h⟩ := row_exists p r ht b m
  refine ⟨ψ,h,fun φ e => ?_⟩
  have eq : φ (V) = ψ (V) := by
    apply mul_right_cancel₀ (ribbonSimpleDimension_ne_zero r b)
    rw [row_codegree p hs r ht φ b e,row_codegree p hs r ht ψ b h]
  have nz : ψ (V) ≠ 0 := by
    intro z
    have c := row_codegree p hs r ht ψ b h
    rw [z,zero_mul] at c
    exact sphericalGlobalDimension_ne_zero p hs c.symm
  suffices φ.toIntLinearMap = ψ.toIntLinearMap from RingHom.ext fun x => LinearMap.congr_fun this x
  apply (simpleBasis ℂ).ext
  intro i
  rw [simpleBasis_apply]
  change φ (of i.rep) = ψ (of i.rep)
  apply mul_left_cancel₀ nz
  rw [← character_induced ψ,← eq,← character_induced φ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have w := DFunLike.congr_fun (e.trans h.symm) (of j.rep)
  simp only [RingHom.comp_apply,forgetRingHom_of] at w
  rw [w]

end CatLib.FusionCenter.Restriction
