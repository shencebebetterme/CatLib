/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:10:20 +08:00
-/
module

public import CatLib.Models.WZW.Fields.ColumnAction
public import CatLib.Modular.WZW.TypeE6Fusion
public import CatLib.Modular.WZW.TypeE6Induction

/-! # The ternary denominator in type E₆ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

def form : ScaledForm .E₆ 3 where
  pos := by decide
  entry := ![![4,3,5,6,4,2],![3,6,6,9,6,3],![5,6,10,12,8,4],
    ![6,9,12,18,12,6],![4,6,8,12,10,5],![2,3,4,6,5,4]]
  check := by decide +kernel

theorem upper : eigenvalueField E₆ k ≤ cyclotomic (3*κ) := form.upper

end CatLib.WZW.TypeE6
