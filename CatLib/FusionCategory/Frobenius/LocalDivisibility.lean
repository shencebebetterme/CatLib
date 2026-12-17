/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:33:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalComponentDimension
public import CatLib.TensorCategory.Module.InternalHomDuality

/-! # Local Frobenius–Perron divisibility

Apply strong Frobenius only to the smaller category E, on the actual
indecomposable component containing J. No divisibility in the ambient
category or normalization hypothesis on the restricted module is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

attribute [local instance] ClosedSimpleClasses.fusionCategory
open scoped CatLib.SerreSubcategory
section
variable {C M : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)


include hd irr ss norm in
/-- The positive conclusion in Theorem 1.4 for an arbitrary module category. -/
theorem local_divisibility (J : M) [Simple J] {H : C}
    (a : ModuleInternalHom C J J H) (mem : E.property H) (strong : StrongFrobenius E.Category) :
    IsIntegral ℤ (E.fpDim / d J) := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let P := orbit E.Category J
  let := fullSubcategoryAction P (stable E.Category J)
  let := (stable E.Category J).linearModuleCategory ℂ
  obtain ⟨fin,sem,_⟩ := orbitStructure E.Category ss J
  let := SimpleClass.fintype ℂ P.FullSubcategory
  let : Nonempty (SimpleClass P.FullSubcategory) := ⟨SimpleClass.of (base E.Category J)⟩
  have ind := orbitIndecomposable E.Category ss J
  obtain ⟨t,⟨ht,nt⟩,_⟩ := existsUnique_moduleFPDimension ℂ ind sem
  have f := proposition10_1 E hd irr ss norm J a t ht nt
  have h := strong P.FullSubcategory ind sem t ht nt (base E.Category J)
  rw [f.at_base.mp ((generated_le_iff E H).mpr mem)] at h
  exact h

include hd irr ss norm in
/-- The FP assertion of Corollary 10.2, with D_J constructed from the internal end. -/
theorem corollary10_2_fp (J : M) [Simple J] {H : C}
    (a : ModuleInternalHom C J J H) (strong : StrongFrobenius (generated H).Category) :
    IsIntegral ℤ ((generated H).fpDim / d J) :=
  local_divisibility _ hd irr ss norm J a (mem_generated H) strong

end

section
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)

theorem regular_ind (C : Type*) [Category* C] [FusionCategory ℂ C] :
    IsIndecomposableSemisimpleAction (C := C) (M := C) := by
  let := regularLinearModuleCategory (C := C) ℂ
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  refine IsIndecomposableSemisimpleAction.of_simple_generator
    (IsMultifusionCategory.semisimple (k := ℂ)) (𝟙_ C) fun j => ?_
  exact ⟨j.rep,(ρ_ j.rep).hom,inferInstance⟩

theorem regular_vector (C : Type*) [Category* C] [FusionCategory ℂ C] :
    IsModuleFPDimension (C := C) ℂ (fusionFPDim (C := C) ℂ) where
  simple_pos := fusionFPDim_rep_pos ℂ
  sum := fusionFPDim_of_decomposition ℂ
  action := fusionFPDim_tensor ℂ

/-- Theorem 1.4, regular-module specialization. -/
theorem regular_fp (X : C) [Simple X] (mem : E.property (X ⊗ (Xᘁ : C)))
    (strong : StrongFrobenius E.Category) :
    IsIntegral ℤ (E.fpDim / fusionFPDim ℂ X) := by
  let := regularLinearModuleCategory (C := C) ℂ
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  exact local_divisibility E (regular_vector C) (regular_ind C)
    (IsMultifusionCategory.semisimple (k := ℂ))
    (fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))).symm X
    (ModuleInternalHom.regular X X) mem strong

theorem local_fp (X : C) [Simple X]
    (strong : StrongFrobenius (generated (X ⊗ (Xᘁ : C))).Category) :
    IsIntegral ℤ ((generated (X ⊗ (Xᘁ : C))).fpDim / fusionFPDim ℂ X) :=
  regular_fp _ X (mem_generated _) strong

end

end CatLib.Frobenius.Local
