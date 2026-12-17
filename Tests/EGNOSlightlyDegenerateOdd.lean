/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:20:51 +08:00
-/
import CatLib.FusionCategory.SuperWitt.OddDimension

open CategoryTheory CatLib
noncomputable section

example {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [BraidedFusionCategory k C] (h : IsSlightlyDegenerate k C)
    (integral : IsIntegralFusion (C := C) k) (large : 2 < fusionGlobalFPDim (C := C) k) :
    ∃ i : SimpleClass C, ∃ n : ℕ, Odd n ∧ fusionFPDim k i.rep = n ∧ ¬ ∀ Y, Centralizes i.rep Y :=
  h.some.exists_odd_simple_outside_center integral large

#print axioms SuperCenter.simple_iso_unit_or_odd
#print axioms SuperCenter.exists_nontransparent_simple
#print axioms SuperCenter.oddLine_multiplicity_tensor_dual
#print axioms SuperCenter.exists_odd_simple_outside_center
