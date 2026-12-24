/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:49:05 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.GaloisRestriction
public import CatLib.FusionCategory.Center.FixedTransfer

/-! # Every repeated constituent sees the exceptional object -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

include h

omit [Fintype (SimpleClass (Center C))] in
theorem pivotal_eigenline (b : L) (s : b.rep ⟶ centralInductionObj ℂ (𝟙_ C))
    (ns : s ≠ 0) (e : transferRepresentation p b.rep (of ρ.rep) s = x • s) :
    HasTransferCharacter p b.rep (pivotalCharacter p) := by
  apply transferCharacter_of_eigenline p _ s ns
  intro i
  rw [← transferRepresentation_of,pivotalCharacter_of]
  by_cases hi : i = ρ
  · rwa [hi]
  have f : of i.rep * of ρ.rep = n i • of ρ.rep := by
    rw [← of_tensor,of_eq_sum_simples ℂ,sum_eq_single ρ]
    · rfl
    · intro j _ hj
      have z := h.no_other_constituent hi hj
      change (fusionMultiplicity ℂ i.rep ρ.rep j.rep : ℤ) • of j.rep = 0
      rw [z,Nat.cast_zero,zero_smul]
    · exact fun hn => (hn (mem_univ ρ)).elim
  have z := congrArg (fun a => transferRepresentation p b.rep a s) f
  simp only [map_mul,Module.End.mul_apply,e,map_smul,map_zsmul,LinearMap.smul_apply] at z
  apply smul_right_injective _ (show x ≠ 0 from
    simple_quantumDimension_ne_zero ℂ (X := ρ.rep) (p.iso.app ρ.rep))
  rw [h.pivotal_dimension p hi]
  dsimp only
  rw [h.fusion_natural hi,Complex.ofReal_natCast]
  simpa only [natCast_zsmul,← Nat.cast_smul_eq_nsmul ℂ,smul_comm x] using z

/-- For an irrational near-integral category every repeated constituent
of the induced unit contains the exceptional simple after restriction. -/
theorem repeated_contains (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) : 0 < coeff b ρ := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨a,d,tr,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  have va : vacuum a.val ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp a.property).2
  obtain ⟨f,m⟩ := h.galois_restriction p hs irr σ ne swap a.val va d
  by_contra! hz
  have fix : σ (pivotalDimension ℂ p b.rep.1) = pivotalDimension ℂ p b.rep.1 := by
    obtain ⟨r,e⟩ := h.object_dimension p b.rep.1
    rw [e,show Module.finrank ℂ (ρ.rep ⟶ b.rep.1) = 0 from Nat.eq_zero_of_le_zero hz]
    simp
  obtain ⟨s,ns⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) by rw [vacuum_induction]; omega)
  have w := transfer_fixed p hs σ.toRingEquiv a.val.rep b.rep tr fix s ns
  have r := congrArg (pivotalCharacter p) f
  rw [pivotalCharacter_of,map_add,map_one,map_zsmul,pivotalCharacter_of,natCast_zsmul,
    nsmul_eq_mul] at r
  rw [r,f,map_add,map_one,map_zsmul,natCast_zsmul,LinearMap.add_apply,Module.End.one_apply,
    ← Nat.cast_smul_eq_nsmul ℂ,LinearMap.smul_apply,add_smul,one_smul,mul_smul] at w
  have t := h.pivotal_eigenline p b s ns (smul_right_injective _
    (show (coeff a.val ρ : ℂ) ≠ 0 by exact_mod_cast m) (add_left_cancel w))
  exact v.ne' (multiplicity_of_transfer p hs b _ t)

end CatLib.IsNearIntegralAt
