/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:07:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PositiveRibbon
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.TensorCategory.Unitary.PositiveStandard
public import CatLib.TensorCategory.Unitary.Twist

/-! # Unitary ribbon structures and positive dimensions

Galindo, *On braided and ribbon unitary fusion categories*, Theorem 3.5.
On a fixed unitary braided fusion category, positivity detects precisely
the ribbons whose traces are computed by standard solutions and whose
twists are unitary. This gives existence in the pseudo-unitary case,
in particular for weakly integral categories.
-/

@[expose] public section
namespace CatLib
open CategoryTheory FusionCenter
variable {C : Type*} [Category* C] [M : UnitaryBraidedFusionCategory C]

/-- The equations `dim i = FPdim i` on simple representatives characterize
unitary ribbons, including the two standard dagger closures on those simples. -/
theorem isUnitaryRibbon_iff_positive (r : RibbonStructure C) :
    IsUnitaryRibbon r ↔ PositiveRibbon r := by
  refine ⟨IsUnitaryRibbon.positive, fun h => ?_⟩
  exact {
    braiding_unitary := M.braiding_unitary
    twist_unitary := r.twist_unitary
    dimension_positive := fun X _ =>
      ⟨_, fusionFPDim_pos_of_nonzero ℂ X (Simple.not_isZero X), h.dimension X⟩
    standard_solutions := h.hasStandardSolutions }

/-- A unitary braiding has a unique unitary ribbon if and only if the
intrinsic global dimension is the Frobenius–Perron dimension. -/
theorem pseudoUnitary_iff_existsUnique_unitaryRibbon :
    IsPseudoUnitary C ↔ ∃! r : RibbonStructure C, IsUnitaryRibbon r := by
  simp_rw [isUnitaryRibbon_iff_positive]
  exact pseudoUnitary_iff_existsUnique_positiveRibbon

/-- Weak integrality of `FPdim C` suffices for existence and uniqueness. -/
theorem existsUnique_unitaryRibbon_of_weaklyIntegral
    (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃! r : RibbonStructure C, IsUnitaryRibbon r := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  exact pseudoUnitary_iff_existsUnique_unitaryRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral hw)

end CatLib
