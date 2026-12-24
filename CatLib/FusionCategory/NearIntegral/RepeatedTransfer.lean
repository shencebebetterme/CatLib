/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:47:42 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.CommutativityCriterion

/-! # Repeated constituents annihilate the exceptional class -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
include h


omit [Fintype (SimpleClass (Center C))] in
theorem eigenline_simple (b : L) (s : b.rep ⟶ centralInductionObj ℂ (𝟙_ C))
    (ns : s ≠ 0) {y : ℂ} (ny : y ≠ 0)
    (e : transferRepresentation p b.rep (of ρ.rep) s = y • s) : vacuum b ≤ 1 := by
  let B := transferBasis p
  have t (i : I) : ∃ c : ℂ, s ≫ B i = c • s := by
    rw [transferBasis_apply,← transferRepresentation_of]
    by_cases hi : i = ρ
    · exact ⟨y,hi.symm ▸ e⟩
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
    refine ⟨(n i : ℂ),smul_right_injective _ ny ?_⟩
    dsimp only
    rw [z,← Int.cast_smul_eq_zsmul ℂ,smul_comm]
  choose c hc using t
  let := mono_of_nonzero_from_simple ns
  let : IsSplitMono s := by
    obtain ⟨r,V,hV,⟨i⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ)
      (centralInductionObj ℂ (𝟙_ C))
    obtain ⟨j,hj⟩ : ∃ j, s ≫ i.hom ≫ Limits.biproduct.π V j ≠ 0 := by
      by_contra! z
      apply ns
      rw [← CategoryTheory.Limits.zero_comp (f := i.inv),Iso.eq_comp_inv]
      apply Limits.biproduct.hom_ext
      intro j
      simp [z]
    let := isIso_of_hom_simple hj
    exact IsSplitMono.mk' ⟨(i.hom ≫ Limits.biproduct.π V j) ≫ inv (s ≫ i.hom ≫ Limits.biproduct.π V j),
      by rw [← Category.assoc,IsIso.hom_inv_id]⟩
  rw [← vacuum_induction]
  apply finrank_le_one_iff.mpr
  refine ⟨s,fun g => ?_⟩
  let f := retraction s ≫ g
  refine ⟨∑ i, B.repr f i * c i,?_⟩
  have z := s ≫= B.sum_repr f
  simp only [Preadditive.comp_sum,Linear.comp_smul,hc,smul_smul,← Finset.sum_smul] at z
  simpa only [f,← Category.assoc,IsSplitMono.id,Category.id_comp] using z


theorem repeated_action (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (ne : σ x ≠ x) (swap : σ x + x = (κ : ℂ))
    (b : L) (v : 1 < vacuum b) (s : b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) (ns : s ≠ 0) :
    transferRepresentation p b.rep (of ρ.rep) s = 0 ∧
    pivotalDimension ℂ p b.rep.1 * σ G = σ (pivotalDimension ℂ p b.rep.1) * G := by
  obtain ⟨a,d,tr,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  have va : vacuum a.val ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp a.property).2
  obtain ⟨f,m⟩ := h.galois_restriction p hs irr σ ne swap a.val va d
  obtain ⟨y,e,q⟩ := transfer_conjugate p σ.toRingEquiv a.val.rep b.rep tr s ns
  rw [f,map_add,map_one,map_zsmul,natCast_zsmul,LinearMap.add_apply,Module.End.one_apply,
    ← Nat.cast_smul_eq_nsmul ℂ,LinearMap.smul_apply] at e
  have nz : (coeff a.val ρ : ℂ) ≠ 0 := by exact_mod_cast m
  have one : y = 1 := by
    by_contra ny
    apply v.not_ge
    apply h.eigenline_simple p b s ns (div_ne_zero (sub_ne_zero.mpr ny) nz)
    apply smul_right_injective _ nz
    dsimp only
    rw [← mul_smul,mul_div_cancel₀ _ nz,sub_smul,one_smul]
    exact eq_sub_of_add_eq' e
  constructor
  · rw [one,one_smul] at e
    have w := add_left_cancel (e.trans (add_zero s).symm)
    exact (smul_eq_zero.mp w).resolve_left nz
  rw [d] at q
  change y * _ = σ (pivotalDimension ℂ p b.rep.1) * (G / σ G) at q
  rw [one,one_mul,← mul_div_assoc] at q
  exact (eq_div_iff ((_root_.map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs))).mp q

theorem repeated_fixed (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (ne : σ x ≠ x) (swap : σ x + x = (κ : ℂ))
    (b : L) (v : 1 < vacuum b) :
    pivotalDimension ℂ p b.rep.1 * σ G = σ (pivotalDimension ℂ p b.rep.1) * G := by
  obtain ⟨s,ns⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) by rw [vacuum_induction]; omega)
  exact (h.repeated_action p hs irr σ ne swap b v s ns).2

end CatLib.IsNearIntegralAt
