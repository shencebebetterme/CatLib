/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:02:20 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedGalois
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.NumberTheory.ComplexStabilizer
public import CatLib.TensorCategory.FPdimValues

/-! # The common field of signed and ordinary weights -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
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
local notation "K" => dimensionField C
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois


omit [Fintype (SimpleClass C)] in
theorem perronMass_vacuum : perronMass C o = (F)⁻¹ := by
  rw [perronMass,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  simp

theorem signedMass_vacuum : signedMass C o = (signedGlobal C)⁻¹ := by
  rw [signedMass,simpleDimension_unit]
  simp

theorem perronMass_quotient (i : I) :
    perronMass C i / perronMass C o = fusionFPDim ℂ i.rep ^ 2 := by
  rw [perronMass_vacuum,perronMass,div_inv_eq_mul,div_mul_cancel₀ _ perronGlobal_pos.ne']

theorem simpleDimension_mem_field (i : I) : simpleDimension C i ∈ K :=
  subset_adjoin ℚ _ ⟨i,rfl⟩


theorem signedGlobal_mem : signedGlobal C ∈ K :=
  sum_mem fun i _ => pow_mem (simpleDimension_mem_field i) _

theorem signedMass_mem (i : I) : signedMass C i ∈ K :=
  div_mem (pow_mem (simpleDimension_mem_field i) _) signedGlobal_mem

theorem perronMass_vacuum_mem : (perronMass C o : ℂ) ∈ K := by
  rw [perronMass_vacuum,Complex.ofReal_inv]
  exact inv_mem globalFPDim_mem_dimensionField

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]

include nd in
/-- When the tensor unit is the unique simple object of FP dimension one,
the ordinary global dimension generates the whole signed dimension field. -/
theorem perronMass_generates (strict : ∀ i : I, i ≠ o → perronMass C o < perronMass C i) :
    K = ℚ⟮(perronMass C o : ℂ)⟯ := by
  let L := ℚ⟮(perronMass C o : ℂ)⟯
  have le : L ≤ K := adjoin_simple_le_iff.mpr perronMass_vacuum_mem
  let := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion le).injective
  refine le_antisymm (adjoin_le_iff.mpr ?_) le
  rintro _ ⟨i,rfl⟩
  refine mem_of_stabilizer L ((Algebra.IsIntegral.isIntegral
    (R := ℚ) (⟨_,simpleDimension_mem_field i⟩ : K)).map (dimensionField C).val) ?_
  intro σ h
  have m := perronMass_action nd σ o
  rw [h _ (mem_adjoin_simple_self ℚ _)] at m
  have f : signedPerm nd σ o = o :=
    Classical.byContradiction fun n => (strict _ n).ne (Complex.ofReal_injective m)
  rw [← signedRow_vacuum nd,signedRow_action,f]


omit [Fintype (SimpleClass (Cover C))] in
theorem conjugate_perronSimple_bound (σ : G) (i : I) :
    ‖σ (fusionFPDim ℂ i.rep : ℂ)‖ ≤ fusionFPDim ℂ i.rep := by
  let f := fusionFPCharacter (C := C) ℂ
  let ψ := σ.toRingEquiv.toRingHom.comp (Complex.ofRealHom.comp f)
  have pos (j : I) : 0 < f (of j.rep) := by
    simpa [f] using fusionFPDim_rep_pos ℂ j
  simpa [ψ,f] using norm_character_le_positive ψ f pos i.rep

include nd in
theorem perronMass_fixed (σ : G) (fix : σ (perronMass C o : ℂ) = (perronMass C o : ℂ))
    (i : I) : σ (perronMass C i : ℂ) = (perronMass C i : ℂ) := by
  have le (j : I) : perronMass C (signedPerm nd σ j) ≤ perronMass C j := by
    apply (div_le_div_iff_of_pos_right (perronMass_pos (C := C) o)).mp
    rw [perronMass_quotient,perronMass_quotient]
    have eq := congrArg σ (congrArg Complex.ofReal (perronMass_quotient j))
    rw [Complex.ofReal_div,Complex.ofReal_pow,map_div₀,map_pow,fix,perronMass_action nd,
      ← Complex.ofReal_div,perronMass_quotient] at eq

    have g := congrArg norm eq
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_pow] at g
    exact g.le.trans (pow_le_pow_left₀ (norm_nonneg _) (conjugate_perronSimple_bound σ j) 2)
  rw [perronMass_action nd]
  exact congrArg Complex.ofReal ((Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp
    (Equiv.sum_comp (signedPerm nd σ) (perronMass C)) i (Finset.mem_univ _))

include nd in
theorem perronMass_mem (i : I) : (perronMass C i : ℂ) ∈ K := by
  have a := grothendieck_character_isIntegral (Complex.ofRealHom.comp
    (fusionFPCharacter (C := C) ℂ)) (of i.rep)
  have b : IsIntegral ℚ (fusionFPDim ℂ i.rep : ℂ) := by
    simpa using a.tower_top (A := ℚ)
  have c : IsIntegral ℚ ((F) : ℂ) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨_,globalFPDim_mem_dimensionField⟩ : K)).map
      (dimensionField C).val
  refine mem_of_stabilizer (K) ?_
    (fun σ h => perronMass_fixed nd σ (h _ perronMass_vacuum_mem) i)
  rw [perronMass,Complex.ofReal_div,Complex.ofReal_pow]
  exact ((mem_algebraicClosure_iff').mp (div_mem
    (mem_algebraicClosure_iff'.mpr (b.pow 2)) (mem_algebraicClosure_iff'.mpr c)))


omit [Fintype (SimpleClass (Cover C))] in
theorem signedGlobal_bounds (σ : G) :
    ((σ (signedGlobal C)).re : ℂ) = σ (signedGlobal C) ∧ 0 < (σ (signedGlobal C)).re ∧
      (σ (signedGlobal C)).re ≤ (F) := by
  rw [signedGlobal_eq (simpleDoubleDualIso (C := C) ℂ)]
  exact conjugate_intrinsicDimension_bounds _ _

omit [Fintype (SimpleClass (Cover C))] in
theorem signedMass_real (σ : G) (i : I) :
    ((σ (signedMass C i)).re : ℂ) = σ (signedMass C i) :=
  Complex.conj_eq_iff_re.mp (dimensionField_conjugates_real C ⟨_,signedMass_mem i⟩ σ)

omit [Fintype (SimpleClass (Cover C))] in
theorem signedMass_re_eq (σ : G) (i : I) :
    (σ (signedMass C i)).re = (σ (simpleDimension C i)).re ^ 2 / (σ (signedGlobal C)).re := by
  apply Complex.ofReal_injective
  rw [signedMass_real,signedMass,map_div₀,map_pow,Complex.ofReal_div,Complex.ofReal_pow,
    (conjugate_simpleDimension_perron σ i).1,(signedGlobal_bounds σ).1]


omit [Fintype (SimpleClass (Cover C))] in
theorem signedMass_re_pos (σ : G) (i : I) : 0 < (σ (signedMass C i)).re := by
  rw [signedMass_re_eq]
  refine div_pos (sq_pos_of_ne_zero ?_) (signedGlobal_bounds σ).2.1
  intro z
  have h := (conjugate_simpleDimension_perron σ i).1
  rw [z,Complex.ofReal_zero] at h
  exact ((map_ne_zero σ).mpr (simpleDimension_ne i)) h.symm

omit [Fintype (SimpleClass (Cover C))] in
theorem signedMass_re_vacuum (σ : G) :
    (σ (signedMass C o)).re = ((σ (signedGlobal C)).re)⁻¹ := by
  rw [signedMass_re_eq,simpleDimension_unit,map_one,Complex.one_re,one_pow,one_div]

theorem conjugate_mass_action (γ σ : G) (i : I) :
    σ (γ (signedMass C i)) = γ (signedMass C (signedPerm nd σ i)) := by
  rw [aut_comm_of_abelian (K) (signedMass_mem i),signedMass_action nd]


omit [Fintype (SimpleClass (Cover C))] in
theorem mass_ratio_vacuum (γ : G) :
    perronMass C o / (γ (signedMass C o)).re = (γ (signedGlobal C)).re / (F) := by
  rw [perronMass_vacuum,signedMass_re_vacuum,inv_div_inv]

omit [Fintype (SimpleClass (Cover C))] in
theorem mass_ratio_min (γ : G) (i : I) :
    perronMass C o / (γ (signedMass C o)).re ≤ perronMass C i / (γ (signedMass C i)).re := by
  rw [mass_ratio_vacuum,le_div_iff₀ (signedMass_re_pos _ _),signedMass_re_eq,perronMass]
  have t := (conjugate_simpleDimension_perron γ i).2
  rw [← (conjugate_simpleDimension_perron γ i).1,Complex.norm_real,Real.norm_eq_abs] at t
  have a := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at a
  rw [mul_comm,div_mul_div_cancel₀ (signedGlobal_bounds _).2.1.ne']
  exact div_le_div_of_nonneg_right a perronGlobal_pos.le

end CatLib.IntrinsicSphericalization
