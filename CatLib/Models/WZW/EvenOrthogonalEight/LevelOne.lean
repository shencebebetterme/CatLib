/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:18:23 +08:00
-/
module

public import CatLib.Models.WZW.EvenOrthogonalEight.Phases
public import CatLib.Models.WZW.Positive
public import CatLib.Models.WZW.Invariant
public import CatLib.Classification.RankFour.Modular.ThreeFermion

@[expose] public section

/-! # The level-one D₄ model realizes the three-fermion rule -/

noncomputable section
namespace CatLib.WZW.EvenOrthogonalEight
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

abbrev S := W typeD 1

theorem rank : Nat.card (SimpleClass S) = 4 := (quantumModel typeD 1).rank.trans card

/-- The modular, pointed WZW category has the Klein four-group rule.
The twist on every nontrivial line is minus one. -/
theorem levelOne :
    (RibbonCategory.ribbon (C := S)).IsPrimeModular ℂ ∧ IsPointedTensorCategory (C := S) ∧
    FusionTable.Relabels (categoryRule ℂ S) (PrimeModularRule.entry .kleinFour).table := by
  refine RibbonStructure.three_fermion (quantumModel typeD 1).modular.modular
    (quantumModel_positive typeD 1) rank ?_
  intro i hi
  obtain ⟨a,rfl⟩ := (quantumModel typeD 1).labels.surjective i
  rw [(quantumModel typeD 1).twistScalar_eq]
  exact twist a fun e => hi (e.symm ▸ quantumModel_labels_vacuum typeD 1)

end CatLib.WZW.EvenOrthogonalEight
