/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:30:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFields
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.LagrangianMorphisms

/-! # Fields of dimensions after condensation

Gannon and Schopieray, arXiv:1912.12260, Lemmas 3.2–3.3.
In the module category multiply the global dimension by the dimension
of the free module on A. The unit term in this positive sum recovers
the dimension of A, even for degenerate braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory IntermediateField Finset
open scoped Classical

theorem BasedRingData.fpDim_mem_of_mul_global {I R : Type*} [Ring R] [Fintype I]
    (B : BasedRingData I R) (hu : B.IsUnital) (K : IntermediateField ℚ ℂ)
    {x : R} (hx : ∀ i, 0 ≤ B.basis.repr x i)
    (m : (B.fpDim x : ℂ) * (B.globalFPDim : ℂ) ∈ K) : (B.fpDim x : ℂ) ∈ K := by
  obtain ⟨u, unit⟩ := show ∃ u, B.basis u = 1 from hu
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  let a (i : I) := x * B.basis i ^ 2
  have rest (j) : 0 ≤ B.basis.repr (∑ i ∈ univ.erase u, a i) j := by
    change 0 ≤ B.basis.coord j _
    rw [map_sum]
    exact sum_nonneg fun i _ => B.mul_coords_nonneg hx
      (B.pow_coords_nonneg (B.basis_coords_nonneg i) 2) j
  apply B.fpDim_mem_of_add hu (B.isTransitive_of_unital hu) K hx rest
  have eu : a u = x := by simp [a, unit]
  change (f _ : ℂ) ∈ K
  rw [add_comm, ← eu, sum_erase_add _ _ (mem_univ u), map_sum]
  simp only [a, map_mul, map_pow, ← Finset.mul_sum, Complex.ofReal_mul]
  exact m

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C]

theorem fusionFPDim_mem_of_mul_global (K : IntermediateField ℚ ℂ) (X : C)
    (m : (fusionFPDim k X : ℂ) * (fusionGlobalFPDim (C := C) k : ℂ) ∈ K) :
    (fusionFPDim k X : ℂ) ∈ K := by
  let := SimpleClass.fintype k C
  rw [fusionFPDim_eq_basedRing, fusionGlobalFPDim_eq_basedRing] at m
  rw [fusionFPDim_eq_basedRing]
  exact (fusionBasedRingData k).fpDim_mem_of_mul_global (fusionBasedRingData_isFusion k).2
    K (fusionObjectClass_nonneg k X) m

set_option backward.isDefEq.respectTransparency false
variable [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
local notation "K₀" => ℚ⟮(fusionGlobalFPDim (C := C) k : ℂ)⟯
include h

theorem etale_fpDim_mem_globalFPField : (fusionFPDim k A : ℂ) ∈ K₀ := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let F := Monad.free (rightModuleMonad A)
  have dim := fusionFPDim_map k F (RightModules.freeTensoratorIso A)
    (RightModules.freeTensorUnitIso A) A
  rw [← dim]
  apply fusionFPDim_mem_of_mul_global
  have nz := (fusionFPDim_pos_of_nonzero k A h.not_isZero).ne'
  rw [dim, RightModules.globalFPDim k A h, ← Complex.ofReal_mul, mul_div_cancel₀ _ nz]
  exact mem_adjoin_simple_self ℚ _

theorem RightModules.globalFPDim_mem_globalFPField :
    letI := fusion k A h
    (fusionGlobalFPDim (C := RightModules A) k : ℂ) ∈ K₀ := by
  let := fusion k A h
  rw [globalFPDim k A h, Complex.ofReal_div]
  exact (K₀).div_mem (mem_adjoin_simple_self ℚ _) (etale_fpDim_mem_globalFPField k A h)

theorem LocalModules.globalFPDim_mem_globalFPField :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    (fusionGlobalFPDim (C := LocalModules A) k : ℂ) ∈ K₀ := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := SimpleClass.fintype k (RightModules A)
  let := SimpleClass.fintype k (LocalModules A)
  let F := (IsLocalModule A).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  have mem := (FusionImage.classes k F ff).fpDim_mem_globalFPField
  rw [FusionImage.fpDim] at mem
  exact (adjoin_simple_le_iff.mpr (RightModules.globalFPDim_mem_globalFPField k A h)) mem

end CatLib
