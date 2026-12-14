import CatLib.Modular.WZW.Pivot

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

#print axioms DynkinType.pivotWord_pairing
#print axioms DynkinType.pivot_groupLike
#print axioms DynkinType.antipode_sq
#print axioms DynkinType.pivotal
