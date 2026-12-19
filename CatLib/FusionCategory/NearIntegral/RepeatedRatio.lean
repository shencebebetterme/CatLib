/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:55:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferAverage
public import CatLib.FusionCategory.NearIntegral.RepeatedBounds

/-! # A lower bound for the exceptional multiplicity at any repeated summand -/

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


open Limits
omit [Fintype (SimpleClass (Center C))] in
theorem ordinary_average : ∃ X : C, averageUnit = of X + of ρ.rep * of ρ.rep ∧
    fusionFPDim ℂ X = (N : ℝ) := by
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  let e : (ρ.repᘁ : C) ≅ ρ.rep :=
    (@SimpleClass.repOfIso _ _ _ (ρ.repᘁ) (simple_rightDual ℂ ρ.rep)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep sd)
  let T := univ.erase ρ
  let X := ⨁ fun i : T => i.val.rep ⊗ (i.val.repᘁ : C)
  have a : of X = ∑ i ∈ T, of i.rep * of (i.repᘁ : C) := by
    dsimp only [X]
    rw [of_biproduct,Finset.sum_subtype T (fun _ => Iff.rfl)]
    · simp only [of_tensor]
    exact inferInstanceAs (Fintype T)
  refine ⟨X,?_,?_⟩
  · rw [averageUnit_eq_sum,← sum_erase_add _ _ (mem_univ ρ),a,of_iso e]
  rw [← fusionFPCharacter_of,a,map_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul,fusionFPCharacter_of,fusionFPCharacter_of,fusionFPDim_dual_rep,
    h.fusion_natural (mem_erase.mp hi).1]
  simp [sq]

theorem repeated_weight (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b) :
    (vacuum b : ℤ) * κ ≤ N * coeff b ρ := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨s,ns⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) by rw [vacuum_induction]; omega)
  have z := (h.repeated_action p hs irr σ ne swap b v s ns).1
  let r := ribbonCenterOfSpherical ℂ p hs
  have t := transfer_average p hs r (centerBraidingTwist_induced p) b s
  obtain ⟨X,a,e⟩ := h.ordinary_average
  rw [a,map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,z,map_zero,add_zero] at t
  have nz := (h.repeated_contains irr b v).ne'
  have q := h.repeated_dimension p hs irr b v
  have nd : pivotalDimension ℂ p b.rep.1 ≠ 0 := by
    intro w
    rw [w,mul_zero] at q
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr nz) (sphericalGlobalDimension_ne_zero p hs)) q.symm
  have ev : transferRepresentation p b.rep (of X) s =
      ((vacuum b : ℂ) * κ / coeff b ρ) • s := by
    apply smul_right_injective _ nd
    dsimp only
    rw [t,← mul_smul]
    congr 1
    have : (coeff b ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr nz
    field_simp
    linear_combination -(vacuum b : ℂ) * q
  have bd := eigenvalue_le _ X ns ev
  rw [e,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero nz)] at bd
  exact_mod_cast bd


/-- A repeated constituent cannot divide every exceptional multiplicity
outside the distinguished Galois constituent. -/
theorem repetition_separates (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (b : L) (v : 1 < vacuum b)
    (a : L) (va : vacuum a = 1) (na : coeff a ρ ≠ 0) (eq : N * (coeff a ρ : ℤ) = κ) :
    vacuum b * coeff a ρ ≤ coeff b ρ ∧
    ∃ c ∈ (inducedUnitSupport (C := C)).erase a, ¬ coeff b ρ ∣ coeff c ρ := by
  have q := h.repeated_weight irr b v
  rw [← eq,mul_left_comm] at q
  have bound : vacuum b * coeff a ρ ≤ coeff b ρ := by
    exact_mod_cast le_of_mul_le_mul_left q h.mass_positive
  refine ⟨bound,?_⟩
  by_contra! bad
  have va' : a ∈ inducedUnitSupport := mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction,va]; decide⟩
  have d := h.repeated_dvd irr b v
  rw [← h.weighted_count,← sum_erase_add _ _ va',va,one_mul] at d
  have dv : coeff b ρ ∣ coeff a ρ :=
    (Nat.dvd_add_right (dvd_sum fun c hc => dvd_mul_of_dvd_right (bad c hc) _)).mp d
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero na) dv))
    ((lt_mul_of_one_lt_left (Nat.pos_of_ne_zero na) v).trans_le bound)

/-- If the support count falls short, the defect is at least twice
the exceptional multiplicity of the Galois constituent. -/
theorem count_gap (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (bad : ¬ IsMulCommutative (GrothendieckRing C)) :
    ∃ m : ℕ, 0 < m ∧ N * (m : ℤ) = κ ∧
      (∑ b ∈ inducedUnitSupport, coeff b ρ) + 2 * m ≤ κ := by
  obtain ⟨_,_,a,va,na,eq⟩ := h.special_pair irr
  obtain ⟨p,_⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  rw [commutative_iff_multiplicity_free p] at bad
  push Not at bad
  obtain ⟨b,v⟩ := bad
  rw [vacuum_induction] at v
  have bd := (h.repetition_separates irr b v a va na eq).1
  have vb : b ∈ inducedUnitSupport := mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction]; omega⟩
  refine ⟨_,Nat.pos_of_ne_zero na,eq,?_⟩
  rw [← h.weighted_count,← sum_erase_add _ _ vb,← sum_erase_add _ (fun j => vacuum j * coeff j ρ) vb,
    add_assoc]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro j hj
    have t := (mem_filter.mp (mem_erase.mp hj).2).2
    rw [vacuum_induction] at t
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero t)
  · have q := Nat.mul_le_mul_right (coeff b ρ) v
    have w := Nat.mul_le_mul_right (coeff a ρ) v
    omega

theorem commutative_iff_small_defect (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    IsMulCommutative (GrothendieckRing C) ↔
      (κ : ℤ) * N < (∑ b ∈ inducedUnitSupport, (coeff b ρ : ℤ)) * N + 2 * κ := by
  constructor
  · intro comm
    have eq := (h.support_count_eq_iff irr).mpr comm
    rw [← Nat.cast_sum,eq]
    obtain ⟨_,_,a,_,na,w⟩ := h.special_pair irr
    have pos := mul_pos h.mass_positive (show (0 : ℤ) < coeff a ρ by omega)
    omega
  · intro t
    by_contra bad
    obtain ⟨m,_,eq,bd⟩ := h.count_gap irr bad
    have z := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr bd) h.mass_positive.le
    push_cast at z
    dsimp only at t eq
    linarith

end CatLib.IsNearIntegralAt
