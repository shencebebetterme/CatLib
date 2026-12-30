/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Homological.FiniteExt
public import CatLib.HopfAlgebra.Cohomology.CoefficientGenerators
public import CatLib.CategoryTheory.Homological.AugmentationModule
public import CatLib.CategoryTheory.Homological.RegularQuotient.Iterate

@[expose] public section
open CatLib

/-! # Finite-dimensional coefficients for regular quotients -/

noncomputable section

universe u

open CategoryTheory Abelian CentralRegular
open scoped ModuleCat

namespace CatLib.HopfCohomology

variable {k A H : Type u} [Field k] [Ring A] [Algebra k A] [Ring H] [HopfAlgebra k H]

/-- The restriction of a finite-dimensional module is finite-dimensional. -/
theorem finiteDimensional_restrictScalars (π : A →ₐ[k] H) (V : ModuleCat.{u} H)
    [FiniteDimensional k V] :
    FiniteDimensional k ((ModuleCat.restrictScalars π.toRingHom).obj V) :=
  LinearEquiv.finiteDimensional (V := V) (V₂ := (ModuleCat.restrictScalars π.toRingHom).obj V)
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => (congrArg (fun h : H => h • v) (π.commutes r)).symm }

end CatLib.HopfCohomology
