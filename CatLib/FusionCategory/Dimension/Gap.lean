/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:26:07 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.LagrangianMorphisms

/-! # Dimension gaps in a split fusion category

Every nonzero summand contributes at least one to FP dimension. In particular, a
nontrivial algebra has dimension at least two because its unit is a proper summand.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

omit [IsAlgClosed k] in
/-- A nonzero object, simple or otherwise, has `FPdim(X) ≥ 1`. -/
theorem one_le_fusionFPDim_of_nonzero (X : C) (nz : ¬ IsZero X) : 1 ≤ fusionFPDim k X := by
  let := AdmitsFusion.ofExisting k C
  exact TensorCategory.FrobeniusPerron.one_le_FPdim k X nz

/-- A proper epimorphism `X ⟶ Y` has `FPdim(Y) + 1 ≤ FPdim(X)`. -/
theorem fusionFPDim_gap_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] (hf : ¬ IsIso f) :
    fusionFPDim k Y + 1 ≤ fusionFPDim k X := by
  have nz : ¬ IsZero (kernel f) := by
    intro h
    let := Preadditive.mono_of_isZero_kernel f h
    exact hf (isIso_of_mono_of_epi f)
  rw [fusionFPDim_kernel_add_of_epi k f, add_comm]
  exact add_le_add_left (one_le_fusionFPDim_of_nonzero k _ nz) _

/-- The FP dimension increases by at least one under a proper monomorphism. -/
theorem fusionFPDim_gap_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (hf : ¬ IsIso f) :
    fusionFPDim k X + 1 ≤ fusionFPDim k Y := by
  let := FusionCategory.projective k X
  let := injective_of_projective X
  let : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) f, Injective.comp_factorThru _ _⟩
  exact fusionFPDim_gap_of_epi k (retraction f) fun h => hf (IsIso.of_mono_retraction f)

/-- A nonzero algebra distinct from the tensor unit as an algebra has `FPdim(A) ≥ 2`. -/
theorem two_le_fusionFPDim_of_nontrivial_algebra (A : C) [MonObj A] (nz : ¬ IsZero A)
    (h : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) : 2 ≤ fusionFPDim k A := by
  let u : Mon.trivial C ⟶ Mon.mk A := default
  have ne : η[A] ≠ 0 := by
    intro z
    apply nz
    apply IsZero.of_epi_eq_zero (λ_ A).hom
    rw [← MonObj.one_mul, z, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Mono η[A] := mono_of_nonzero_from_simple ne
  have proper : ¬ IsIso η[A] := by
    intro i
    let : IsMonHom η[A] := u.isMonHom_hom
    exact h ⟨Mon.mkIso' (asIso η[A])⟩
  have gap : fusionFPDim k (𝟙_ C) + 1 ≤ fusionFPDim k A := fusionFPDim_gap_of_mono k η[A] proper
  rw [fusionFPDim_unit] at gap
  norm_num at gap
  exact gap

end CatLib
