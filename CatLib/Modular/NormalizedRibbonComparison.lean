/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:38:04 +08:00
-/
module

public import CatLib.Modular.NormalizedChoices
public import CatLib.Modular.NormalizedRibbon

/-! # The nonspherical normalized matrix of a ribbon category (EGNO 8.19.3) -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionCenter
open scoped Classical
namespace CatLib.BraidedFusionTrace
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C) (r : RibbonStructure C)

/-- The Hopf link is the mixed trace multiplied by the two ribbon dimensions. -/
theorem sMatrix_eq_dims_mul_normalizedS (i j : SimpleClass C) :
    r.sMatrix k i j = ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k r j *
      normalizedS k ψ i.rep j.rep := by
  let p := r.toBraidingTwist.toPivotal
  have eq := tensorComparison_link_trace_of_iso k ψ i.rep j.rep (p.iso.app i.rep) (p.iso.app j.rep)
  change quantumDimension k ((doubleBraiding i.rep j.rep).hom ≫
    (p.iso.hom.app i.rep ⊗ₘ p.iso.hom.app j.rep) ≫ (doubleDualTensor i.rep j.rep).hom) = _ at eq
  rw [← p.tensor] at eq
  exact (r.sMatrix_apply k i j).trans eq

/-- For any choice of the nonspherical comparison, the normalized matrix
equals the ribbon S-matrix divided entrywise by the two ribbon dimensions. -/
theorem normalizedS_eq_normalizedRibbonMatrix (i j : SimpleClass C) :
    normalizedS k ψ i.rep j.rep = normalizedRibbonMatrix k r i j := by
  let p := r.toBraidingTwist.toPivotal
  have eq := sMatrix_eq_dims_mul_normalizedS k ψ r i j
  change _ = r.sMatrix k i j / (rightDim k p.iso i.rep * rightDim k p.iso j.rep)
  rw [eq, eq_div_iff (mul_ne_zero (rightDim_ne_zero k p.iso i.rep) (rightDim_ne_zero k p.iso j.rep))]
  exact mul_comm _ _

/-- On a pre-modular category invertibility of the matrix of mixed traces
is equivalent to the usual modularity of the ribbon structure. -/
theorem normalizedS_isUnit_iff_modular [Fintype (SimpleClass C)] :
    IsUnit (Matrix.of fun i j : SimpleClass C => normalizedS k ψ i.rep j.rep) ↔ r.IsModular k := by
  have m : (Matrix.of fun i j : SimpleClass C => normalizedS k ψ i.rep j.rep) =
      normalizedRibbonMatrix k r := by
    ext i j
    exact normalizedS_eq_normalizedRibbonMatrix k ψ r i j
  rw [m, normalizedRibbonMatrix_isUnit_iff k r]

end CatLib.BraidedFusionTrace
