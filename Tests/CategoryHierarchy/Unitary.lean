/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:44:35 +08:00
-/
import CatLib.TensorCategory.Unitary.PseudoUnitary

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

noncomputable section

variable {C : Type*} [Category* C] [UMTC C]

example {X Y : C} (f : X ⟶ Y) : dagger (dagger f) = f := DaggerCategory.dagger_dagger f

example {X : C} (f : X ⟶ X) :
    (PivotalCategory.pivotal (C := C)).leftTrace f = (PivotalCategory.pivotal (C := C)).rightTrace f :=
  SphericalCategory.traceSpherical f

example {X : C} (f : X ⟶ X) :
    SphericalCategory.trace f = ((RibbonCategory.ribbon (C := C)).trace f).asHom :=
  RibbonCategory.trace_eq f

example (X Y : C) : IsUnitaryIso (β_ X Y) :=
  UnitaryBraidedFusionCategory.braiding_unitary X Y

example : (RibbonCategory.ribbon (C := C)).IsModular ℂ :=
  (inferInstance : ModularFusionCategory ℂ C).modular

example : (RibbonCategory.ribbon (C := C)).HasStandardSolutions :=
  UnitaryRibbonFusionCategory.standardSolutions

example (X : C) [Simple X] : ∃ d : ℝ, 0 < d ∧
    (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      ((RibbonCategory.ribbon (C := C)).trace (𝟙 X)) = (d : ℂ) :=
  UnitaryRibbonFusionCategory.dimension_positive X

example : PseudoUnitaryFusionCategory C := inferInstance
example : UFC C := inferInstance
example : ModularTensorCategory ℂ C := inferInstance

-- Form the matrix with any chosen finite enumeration of the simples.
example [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    IsUnit ((RibbonCategory.ribbon (C := C)).sMatrix ℂ) :=
  ModularFusionCategory.isUnit_sMatrix ℂ

-- A finite labeling supplies its own enumeration.
example {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    IsUnit (((RibbonCategory.ribbon (C := C)).sMatrix ℂ).submatrix e e) := by
  classical
  let := Fintype.ofEquiv (Fin n) e
  exact (Matrix.isUnit_submatrix_equiv e e).2 (ModularFusionCategory.isUnit_sMatrix ℂ)
