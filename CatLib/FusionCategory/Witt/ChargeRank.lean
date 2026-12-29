/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:37:39 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Witt.MinimalDimension

/-! # A dimension bound for condensation at nontrivial central charge

The central charge of a positive ribbon survives condensation. A nontrivial
phase forces at least two simple classes both before and after condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}

theorem two_le_globalFPDim_of_charge_ne_one (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r ≠ 1) :
    2 ≤ fusionGlobalFPDim (C := X.C) ℂ :=
  two_le_globalFPDim_of_class_ne_zero (X:=X) (fun z => h (charge_eq_one_of_class_zero z hr))

theorem two_le_local_globalFPDim_of_charge_ne_one (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r ≠ 1) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) :
    2 * fusionFPDim ℂ A ^ 2 ≤ fusionGlobalFPDim (C := X.C) ℂ :=
  two_le_local_globalFPDim_of_class_ne_zero (X:=X)
    (fun z => h (charge_eq_one_of_class_zero z hr)) A ha

end CatLib.Witt
