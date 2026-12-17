/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Recognition
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Recognition
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Classification
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Existence
public import CatLib.TensorCategory.Module.MoritaLinearEquivalence

/-! # From the exceptional and Hecke data to the two classifications

The source data are the exceptional center and connection coordinates,
the marked Hecke rules and pseudo-unitarity. Recognition of a positive
realization and endpoint reversal follow from the elementary interchange
calculation. Theorem 1.2 uses the odd Morita bimodule and the X₆ calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalOpposite HeckeRules SemisimpleModuleModel
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C P : Type} [Category.{0} C] [Category.{0} P]
    [FusionCategory ℂ C] [FusionCategory ℂ P]
    (p : HeckeCenter P) (seven : NoncommutativeSeven P)
    (H : HeckeRules C) (pu : IsPseudoUnitary C)

include p seven H pu

/-- Theorem 3.1 with the modular data of [12] and a positive realization
of the three generator columns. -/
theorem theorem3_1 (M : SemisimpleModuleModel.{0} ℂ P) :
    Nonempty (MoritaDualEquivalence (C := P) (D := C) ℂ M.carrier) ↔
      Nat.card (SimpleClass M.carrier) = 2 := by
  refine ⟨fun ⟨t⟩ => (p.theorem3_1_rules seven M t).mp ⟨H⟩, fun rank => ?_⟩
  obtain ⟨K⟩ := (p.theorem3_1_rules seven M M.comparison).mpr rank
  obtain ⟨e,⟨mon⟩,add,lin,_⟩ := H.equivalence_of_positive K pu (p.partner M).pseudoUnitary
  exact ⟨M.comparison.ofTensorEquivalence e⟩

theorem morita_of_two (two : GoldenRatio.HasRankTwoModule P) :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ P C := by
  obtain ⟨M,rank,_⟩ := p.hecke_partner seven two
  exact ⟨M.carrier,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    exactAction M,(p.theorem3_1 seven H pu M).mpr rank⟩

variable (six : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Cells i.rep))

include six

theorem morita_from_cells : AreCategoricallyMoritaEquivalent.{0,0} ℂ P C :=
  p.morita_of_two seven H pu (p.exceptional_two (p.exceptional_iff.mp seven)
    six)

/-- The two Morita classes and the counts of Theorem 1.1, including
the seven simple dimension lists and invertible counts of Table 1. -/
theorem theorem1_1_of_cells
    (five : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 3 + 6*φ →
      Nonempty (AlgebraX5.Cells i.rep)) :
    Classification C ∧ moritaClass ℂ P = moritaClass ℂ C ∧ Nat.card (moritaClass ℂ P) = 7 := by
  have b := p.morita_from_cells seven H pu six
  obtain ⟨h,M,_,hm,⟨t⟩⟩ := p.comparison_at_two H b seven
  obtain ⟨F,⟨mon⟩,add,lin,eq,swap⟩ := H.reversing_of_positive pu
  have a : X5Presentations M := by
    let := finite_model M
    let := mixedFusion M
    let := (mixedFusion M).rigid
    exact AlgebraX5.transport t.reverseEquivalence five
  have result := h.classification_of_cells H swap hm a
    (RankTen.Path.cells H.e H.unit H.fusion (H.presentation h.pseudoUnitary).some)
  exact ⟨result,b.moritaClass_eq,by rw [b.moritaClass_eq,result.seven]⟩

omit p seven six in
/-- The three conclusions of Theorem 1.2 from the exceptional and
Hecke data. The odd bimodule is only used for the last conclusion. -/
theorem theorem1_2_of_cells (A B : FusionModel.{0,0,0} ℂ)
    (a : HeckeCenter A.carrier) (r : NoncommutativeSeven A.carrier)
    (conn : ∀ i : SimpleClass A.carrier, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Cells i.rep))
    (odd : AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier B.carrier)
    (q : NoncommutativeSeven B.carrier) :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier C ∧ HaveEquivalentCenters ℂ A.carrier C ∧
    ∃ e : A.carrier ≌ B.carrier, e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  have b := a.morita_from_cells r H pu conn
  obtain ⟨h,M,_,hm,⟨t⟩⟩ := a.comparison_at_two H b r
  obtain ⟨F,⟨mon⟩,add,lin,eq,swap⟩ := H.reversing_of_positive pu
  exact ⟨b,b.equivalentCenters,h.even_parts H swap hm A B t odd q.1 q.2⟩

end CatLib.MoritaClassification.HeckeCenter
