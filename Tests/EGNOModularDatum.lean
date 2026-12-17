/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:06:28 +08:00
-/
import CatLib.Modular.DatumOfRibbon

/-! Regression checks for the modular datum attached to a category (EGNO 8.17.2). -/

open CatLib CatLib.FusionCenter CategoryTheory
open scoped Classical

noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)

example : (modularDatumOfRibbon k r hm).Categorification C :=
  categorificationOfRibbon k r hm

example (i j : SimpleClass C) :
    ((modularDatumOfRibbon k r hm).based.basis i).val j =
      r.sMatrix k i j / r.sMatrix k (fusionUnitClass k) j :=
  (modularDatumOfRibbon k r hm).basis_apply i j

example (i : SimpleClass C) :
    (categorificationOfRibbon k r hm).ringEquiv
      ((modularDatumOfRibbon k r hm).based.basis i) = GrothendieckRing.of i.rep :=
  (categorificationOfRibbon k r hm).on_basis i

#print axioms CatLib.BasedRingData.map
#print axioms CatLib.FusionCenter.normalizedRowMap_injective
#print axioms CatLib.FusionCenter.modularDatumOfRibbon
#print axioms CatLib.FusionCenter.categorificationOfRibbon
