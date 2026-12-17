/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:12:19 +08:00
-/
import CatLib.Modular.WZW.PivotTrace

/-! # A pivot from the positive roots, at every rank and level -/

open CatLib CatLib.WZW CategoryTheory
noncomputable section
variable (t : DynkinType) (k : ℕ)

example : PivotalStructure (FiniteModuleRep ℂ (t.restricted k)) := t.pivotal k

example : IsGroupLikeElem ℂ (t.pivot k).val := t.pivot_groupLike k

example (i : Fin t.rank) (n : ℕ) :
    let x := QuantumGroup.Lusztig.dp (t.quantumDatum k) .neg i n
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ x) =
      (t.pivot k).val * x * (t.pivot k).inv :=
  t.antipode_sq k _

example : QuantumGroup.wordPairing (DynkinType.G₂.quantumDatum 1)
    DynkinType.G₂.pivotWord 0 = 6 := DynkinType.G₂.pivotWord_pairing 1 0

open QuantumGroup.Lusztig

example (X : t.Representations k) {I : Type} [Fintype I]
    (p : WeightBasis (t.quantumDatum k) X I) :
    ((t.pivotal k).dim X).asHom.hom.hom (1 : ℂ) = ∑ i, t.pivotPhase k (p.degree i) :=
  t.pivotalDim_weightBasis k p

example :
    ((t.pivotal k).dim (FiniteModuleRep.unit ℂ (t.restricted k))).asHom.hom.hom
      (1 : ℂ) = (1 : ℂ) := by
  rw [t.pivotalDim_weightBasis k (WeightBasis.unit (t.quantumDatum k))]
  simp [WeightBasis.unit]
  rfl

#print axioms DynkinType.pivotWord_pairing
#print axioms DynkinType.pivot_groupLike
#print axioms DynkinType.antipode_sq
#print axioms DynkinType.pivotal
#print axioms DynkinType.pivot_action
#print axioms DynkinType.pivotalTrace_weightBasis
#print axioms DynkinType.pivotalDim_weightBasis
