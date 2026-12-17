/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:44:00 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleTrace
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.Witt.CenterPositivity

/-! # Positivity descends to local modules

Both `FPdim` and the ribbon dimension on `U(M)` differ from their local
counterparts by the dimension of `A`. For a positive ambient ribbon this
factor is the nonzero scalar `FPdim(A)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) {r : RibbonStructure C}

/-- The actual descended twist `θ_M = θ_{U(M)}` gives a positive ribbon on
`C_A⁰` whenever the ambient ribbon is positive. -/
theorem positiveRibbon (hr : PositiveRibbon r) :
    letI := braidedFusion ℂ A h
    PositiveRibbon (ribbon ℂ A h r (hr.twist_eq_id h)) := by
  let := h.1.1
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have hn : ribbonTrace ℂ r A (𝟙 A) ≠ 0 := by
    rw [hr.dimension_eq_fpDim,Complex.ofReal_ne_zero]
    exact (fpDim_pos_of_connectedEtale ℂ h).ne'
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  apply mul_left_cancel₀ hn
  erw [← ribbonTrace_forget ℂ A h r (hr.twist_eq_id h) hn i.rep (𝟙 i.rep),
    (forget A).map_id, hr.dimension_eq_fpDim, hr.dimension_eq_fpDim,
    fpDim_carrier ℂ A h i.rep, Complex.ofReal_mul]

/-- Pseudo-unitarity passes from a braided fusion category to `C_A⁰`.
The ambient braiding need not be nondegenerate. -/
theorem pseudoUnitary (pu : IsPseudoUnitary C) :
    letI := braidedFusion ℂ A h
    IsPseudoUnitary (LocalModules A) := by
  let := braidedFusion ℂ A h
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  exact pseudoUnitary_iff_positiveRibbon.mpr ⟨_, positiveRibbon A h hr⟩

end CatLib.LocalModules
