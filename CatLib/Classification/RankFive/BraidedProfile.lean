/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:12:00 +08:00
-/
module

public import CatLib.Classification.RankFive.MassOrbit
public import CatLib.FusionCategory.Sphericalization.BraidedMassField

/-! # The orbit profile of a nondegenerate braided fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

open IntermediateField
open scoped IntermediateField
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

open TensorCategory.FrobeniusPerron

/-- In the absence of nontrivial invertible classes the positive mass
has a unique minimum, indexed by the tensor unit. -/
theorem perronMass_strict [Subsingleton (Skeleton C)ˣ] (i : I) (ne : i ≠ o) :
    perronMass C o < perronMass C i := by
  let := AdmitsFusion.ofExisting ℂ C
  have h : 1 < fusionFPDim ℂ i.rep := by
    refine (one_le_FPdim ℂ i.rep (Simple.not_isZero _)).lt_of_ne fun eq => ne ?_
    let t := ((isTensorInvertible_iff_isUnit i.rep).mp
      ((isInvertible_iff_FPdim_eq_one ℂ i.rep).mpr eq.symm)).unit
    have rep : toSkeleton i.rep = toSkeleton (𝟙_ C) :=
      congrArg Units.val (Subsingleton.elim t 1)
    exact SimpleClass.eq_of_iso
      ((toSkeleton_eq_toSkeleton_iff.mp rep).some ≪≫ (fusionUnitClassRepIso ℂ).symm)
  rw [← one_lt_div (perronMass_pos _),perronMass_quotient]
  exact one_lt_pow₀ h (by decide)


variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]
    (γ : G) (maximum : ∀ σ : G, (σ (signedGlobal C)).re ≤ (γ (signedGlobal C)).re)

include nd in
theorem mixed_mass_bound (σ : G) :
    1 ≤ ∑ i, (γ (signedMass C (signedPerm nd σ i))).re *
      (perronMass C i / (γ (signedMass C i)).re) := by
  obtain ⟨n,eq⟩ := mixed_mass_integer nd γ (σ * γ)
  have a : ∑ i, (γ (signedMass C (signedPerm nd σ i))).re *
      (perronMass C i / (γ (signedMass C i)).re) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_intCast,← eq]
    simp only [Complex.ofReal_mul,Complex.ofReal_div,signedMass_real,AlgEquiv.mul_apply,
      conjugate_mass_action nd γ σ]
  have hn : 0 < (n : ℝ) := by
    rw [← a]
    exact Finset.sum_pos' (fun i _ => (mul_pos (signedMass_re_pos _ _)
      (div_pos (perronMass_pos _) (signedMass_re_pos _ _))).le)
      ⟨o,Finset.mem_univ _,mul_pos (signedMass_re_pos _ _) (div_pos
        (perronMass_pos _) (signedMass_re_pos _ _))⟩
  rw [a]
  have b : 0 < n := by exact_mod_cast hn
  exact_mod_cast (show 1 ≤ n by omega)


variable [Subsingleton (Skeleton C)ˣ]

/-- Profile after choosing a maximal conjugate of the intrinsic dimension.
The ordinary mass vector retains its positive numbering. -/
def braidedProfile : MassProfile I where
  unit := o
  K := dimensionField C
  finite := dimensionField_finite C
  galois := dimensionField_isAbelianGalois C
  π := signedPerm nd
  x := perronMass C
  q i := (γ (signedMass C i)).re
  xpos := perronMass_pos
  qpos := signedMass_re_pos γ
  xsum := perronMass_sum
  qsum := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [signedMass_real,← map_sum,signedMass_sum,map_one,Complex.ofReal_one]
  xmem := perronMass_mem nd
  qmem i := by
    rw [signedMass_real]
    exact aut_mem_of_normal (dimensionField C) (signedMass_mem i) γ
  field_eq := perronMass_generates nd perronMass_strict
  xmin := perronMass_strict
  xaction := perronMass_action nd
  qaction σ i := by
    rw [signedMass_real,signedMass_real,conjugate_mass_action nd]
  ratio i := by
    rw [signedMass_real]
    exact mass_ratio_integral nd γ i

  qmin σ := by
    rw [← conjugate_mass_action nd γ σ,signedMass_re_vacuum γ]
    change _ ≤ ((σ * γ) (signedMass C o)).re
    rw [signedMass_re_vacuum]
    simpa only [one_div] using
      one_div_le_one_div_of_le (signedGlobal_bounds _).2.1 (maximum (σ * γ))
  amin := mass_ratio_min γ
  mixed := mixed_mass_bound nd γ

end CatLib.RankFive
