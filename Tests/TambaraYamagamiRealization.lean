/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:30:24 +08:00
-/
import CatLib.Models.TambaraYamagami.CategoricalDimension
import CatLib.Models.TambaraYamagami.Cyclic
import CatLib.Models.TambaraYamagami.Catalog
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The two values of `cyclicTau 3 ε` give fusion categories with the same rank-four table. -/

noncomputable section
open CatLib CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

namespace Tests.TambaraYamagamiRealization

variable (ε : ℤˣ)

abbrev C := TambaraYamagami.Category (cyclicBicharacter 3) (cyclicTau 3 ε)
abbrev L := line (cyclicBicharacter 3) (cyclicTau 3 ε)

example : FusionCategory ℂ (C ε) := inferInstance
example : Nat.card (SimpleClass (C ε)) = 4 := by
  simpa [C, ZMod.card] using TambaraYamagami.rank (cyclicBicharacter 3) (cyclicTau 3 ε)

-- In this example the two nontrivial group lines are dual to one another.
example : ExactPairing (L ε (.grp 1)) (L ε (.grp (-1))) :=
  linePairing _ _ (.grp 1)

example : L ε .duality ⊗ L ε .duality ≅ ⨁ fun a : ZMod 3 => L ε (.grp a) :=
  dualityTensorDuality _ _

example : categoryTable ℂ ((recoupling (cyclicBicharacter 3) (cyclicTau 3 ε)).numbering
    cyclicThreeLabels) = RankFour.Model.tambaraYamagamiC3.table :=
  (categoryTable_eq _ _ _).trans cyclicThree_table.symm

example : fusionFPDim ℂ (L ε .duality) = Real.sqrt 3 := by
  refine (line_fpDim (cyclicBicharacter 3) (cyclicTau 3 ε) .duality).trans ?_
  simp [ZMod.card]

example : fusionGlobalFPDim (C := C ε) ℂ = 6 := by
  refine (TambaraYamagami.globalFPDim (cyclicBicharacter 3) (cyclicTau 3 ε)).trans ?_
  rw [ZMod.card]
  norm_num

#print axioms CatLib.TambaraYamagami.recoupling
#print axioms CatLib.TambaraYamagami.fusionStructure
#print axioms CatLib.TambaraYamagami.dualityTensorDuality
#print axioms CatLib.TambaraYamagami.categoryTable_eq
#print axioms CatLib.TambaraYamagami.realization
#print axioms CatLib.TambaraYamagami.fpDim_eq_sum
#print axioms CatLib.TambaraYamagami.globalFPDim

end Tests.TambaraYamagamiRealization
