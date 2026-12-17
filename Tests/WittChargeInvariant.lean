/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:45:40 +08:00
-/
module

import CatLib.FusionCategory.Witt.ChargeInvariant

/-! # Positive central charge under Witt equivalence and local condensation -/

open CategoryTheory CatLib CatLib.Witt CatLib.FusionCenter

variable {X Y : Model ℂ} [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}

/-- Test the stable formulation, allowing unrelated centers on the two sides. -/
example (h : StablyEquivalent X Y) (hr : PositiveRibbon r) (hs : PositiveRibbon s) :
    multiplicativeCentralCharge r = multiplicativeCentralCharge s :=
  charge_eq_of_class_eq ((class_eq_iff_stablyEquivalent X Y).mpr h) hr hs

/-- A positive ribbon category with a Lagrangian algebra has phase one. -/
example (A : X.C) [MonObj A] (lag : IsLagrangianAlgebra ℂ A) (hr : PositiveRibbon r) :
    multiplicativeCentralCharge r = 1 :=
  charge_eq_one_of_class_zero (zero_of_lagrangian X A lag) hr

/-- Both positivity and equality of phases hold for the inherited ribbon.
No independent twist or positivity hypothesis is made on the local category. -/
example (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    [Fintype (SimpleClass (LocalModules A))] (hr : PositiveRibbon r) :
    letI := LocalModules.braidedFusion ℂ A h
    ∃ t : RibbonStructure (LocalModules A), PositiveRibbon t ∧
      multiplicativeCentralCharge t = multiplicativeCentralCharge r :=
  ⟨_, LocalModules.positiveRibbon A h hr, charge_local A h hr⟩

#print axioms CatLib.Witt.charge_eq_of_class_eq
#print axioms CatLib.Witt.charge_eq_one_of_class_zero
#print axioms CatLib.LocalModules.ribbonTrace_forget
#print axioms CatLib.LocalModules.positiveRibbon
#print axioms CatLib.LocalModules.pseudoUnitary
#print axioms CatLib.Witt.charge_local
#print axioms CatLib.Witt.Model.pseudoUnitary_rightModules
