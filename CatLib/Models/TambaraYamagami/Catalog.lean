/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:04:36 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Table
public import CatLib.Models.RankThree.Tables
public import CatLib.Models.RankFour.Catalog
public import CatLib.Models.RankFive.Tables
public import CatLib.Models.RankSix.Tables
public import Mathlib.Data.ZMod.Basic

/-! # Tambara–Yamagami fusion rules in the low-rank catalogs

Each equivalence gives the simple labels in catalog order. Transporting the
family's multiplicities along it recovers the entire indicated table.
-/

@[expose] public section
namespace CatLib.TambaraYamagami

/-- The simple labels in the order of `RankThree.table .ising`. -/
def isingLabels : Fin 3 ≃ Label (ZMod 2) where
  toFun := ![.grp 0, .duality, .grp 1]
  invFun
    | .grp a => ![0, 2] a
    | .duality => 1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem ising_table : RankThree.table .ising = table isingLabels := by decide +kernel

/-- The simple labels in the order of `RankFour.Model.tambaraYamagamiC3.table`. -/
def cyclicThreeLabels : Fin 4 ≃ Label (ZMod 3) where
  toFun := ![.grp 0, .duality, .grp 1, .grp 2]
  invFun
    | .grp a => ![0, 2, 3] a
    | .duality => 1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem cyclicThree_table : RankFour.Model.tambaraYamagamiC3.table = table cyclicThreeLabels := by decide +kernel

/-- The simple labels in the order of `RankFive.table .tyC4`. -/
def cyclicFourLabels : Fin 5 ≃ Label (ZMod 4) where
  toFun := ![.grp 0, .grp 1, .grp 2, .grp 3, .duality]
  invFun
    | .grp a => ![0, 1, 2, 3] a
    | .duality => 4
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem cyclicFour_table : RankFive.table .tyC4 = table cyclicFourLabels := by decide +kernel

/-- The simple labels in the order of `RankFive.table .tyKlein`. -/
def kleinFourLabels : Fin 5 ≃ Label (ZMod 2 × ZMod 2) where
  toFun := ![.grp (0,0), .grp (0,1), .grp (1,0), .grp (1,1), .duality]
  invFun
    | .grp (a,b) => ![![0,1], ![2,3]] a b
    | .duality => 4
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem kleinFour_table : RankFive.table .tyKlein = table kleinFourLabels := by decide +kernel

/-- The simple labels in the order of `RankSix.table .m1_7`. -/
def cyclicFiveLabels : Fin 6 ≃ Label (ZMod 5) where
  toFun := ![.grp 0, .grp 1, .grp 4, .grp 3, .grp 2, .duality]
  invFun
    | .grp a => ![0, 1, 4, 3, 2] a
    | .duality => 5
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem cyclicFive_table : RankSix.table .m1_7 = table cyclicFiveLabels := by decide +kernel

end CatLib.TambaraYamagami
