/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:23:14 +08:00
-/
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory MonoidalCategory

noncomputable section

variable (t : DynkinType) (k : ℕ)

example : Model t k := quantumModel t k
example : ModularTensorCategory ℂ (W t k) := inferInstance
example : ModularTensorCategory ℂ (W .E₈ 2) := inferInstance
example : Weight t k ≃ SimpleClass (W t k) := (quantumModel t k).labels
example (a : Weight t k) : W t k := (quantumModel t k).line a
example : ModularTensorCategory ℂ (quantumModel t k).C := inferInstance
example : ModularTensorCategory ℂ (t.survivingClosed k).Supported := t.modular k
example (a : Weight t k) : a.HasAlcoveCharacter := t.characters a

example : Nat.card (SimpleClass (quantumModel t k).C) = Fintype.card (Weight t k) :=
  (quantumModel t k).rank

example (a : Weight t k) :
    let m := quantumModel t k
    (RibbonCategory.ribbon (C := m.C)).θ.hom.app (m.line a) = a.twist • 𝟙 (m.line a) :=
  (quantumModel t k).twist a

example (a : Weight t k) :
    let m := quantumModel t k
    m.labels (t.charge k a) = fusionDualClass ℂ (m.labels a) :=
  quantumModel_labels_charge t k a

example (a b c : Weight t k) :
    let m := quantumModel t k
    t.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  quantumModel_verlinde_finrank t k a b c

example (a b c : Weight t k) : ∃ n : ℕ, t.verlinde k a b c = (n : ℂ) :=
  t.verlinde_nat k a b c

example :
    let m := quantumModel t k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  quantumModel_normalizedS t k

/- A tensor multiplicity greater than one in an actual modular category. -/
example :
    let m := quantumModel (.A 2) 3
    let X := m.line A2Adjoint.adjoint
    Module.finrank ℂ (X ⟶ X ⊗ X) = 2 := by
  have e := quantumModel_verlinde_finrank (.A 2) 3
    A2Adjoint.adjoint A2Adjoint.adjoint A2Adjoint.adjoint
  rw [A2Adjoint.multiplicity] at e
  exact_mod_cast e.symm

#print axioms DynkinType.survivingClosed
#print axioms DynkinType.quantum_dimension
#print axioms DynkinType.characters
#print axioms DynkinType.modular
#print axioms DynkinType.verlinde_nat
#print axioms quantumModel
#print axioms quantumModel_labels_vacuum
#print axioms quantumModel_labels_charge
#print axioms quantumModel_qdim
#print axioms quantumModel_normalizedS
#print axioms quantumModel_verlinde_finrank
