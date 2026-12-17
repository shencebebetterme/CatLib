/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:08:05 +08:00
-/
import CatLib.Models.WZW.A1QuantumModel

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumRankOne k).C := inferInstance

example (k : ℕ) : Nat.card (SimpleClass (Model.quantumRankOne k).C) = k + 1 :=
  A1Step.rank k

example (k : ℕ) (a b c : Weight (.A 1) k) :
    (Module.finrank ℂ ((Model.quantumRankOne k).line c ⟶
      (Model.quantumRankOne k).line a ⊗ (Model.quantumRankOne k).line b) : ℂ) =
      (DynkinType.A 1).verlinde k a b c :=
  A1Step.finrank_verlinde k a b c

example (k : ℕ) :
    let v := Weight.vacuum (.A 1) k
    let m := Model.quantumRankOne k
    (DynkinType.A 1).normalizedS k v v •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      (DynkinType.A 1).normalizedS k :=
  A1Step.normalizedS k

#print axioms DynkinType.normalizedS_of_multiplicity
#print axioms A1Step.finrank_verlinde
#print axioms A1Step.normalizedS
#print axioms A1Step.modular
#print axioms Model.quantumRankOne
