module

public import papers.MoritaClassification.Recognition
public import papers.MoritaClassification.Adjacent.Universal
public import papers.MoritaClassification.Classification
public import papers.MoritaClassification.Ten.PathCells
public import papers.MoritaClassification.AlgebraX5.Transport
public import papers.MoritaClassification.AlgebraX6.Transport
public import CatLib.TensorCategory.Module.MoritaLinearEquivalence

/-! # From the exceptional and Hecke data to the two classifications

The source data are the exceptional center and connection coordinates,
the marked Hecke rules and generator universal property, and the diagram
extension. Theorem 1.2 uses the odd Morita bimodule and neither the X₅
coordinates nor the rank-ten path calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalOpposite HeckeRules SemisimpleModuleModel
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C P E : Type} [Category.{0} C] [Category.{0} P] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ P] [FusionCategory ℂ E]
    (p : HeckeCenter P) (seven : NoncommutativeSeven P)
    (H : HeckeRules C) (universal : H.Universal)

include p seven H universal

/-- Theorem 3.1 with the modular data of [12] and the generator
universal property of [8] as inputs. -/
theorem theorem3_1 (M : SemisimpleModuleModel.{0} ℂ P) :
    Nonempty (MoritaDualEquivalence (C := P) (D := C) ℂ M.carrier) ↔
      Nat.card (SimpleClass M.carrier) = 2 := by
  refine ⟨fun ⟨t⟩ => (p.theorem3_1_rules seven M t).mp ⟨H⟩, fun rank => ?_⟩
  obtain ⟨K⟩ := (p.theorem3_1_rules seven M M.comparison).mpr rank
  obtain ⟨e,⟨mon⟩,add,lin,_⟩ := H.equivalence universal K (p.partner M).pseudoUnitary
  exact ⟨M.comparison.ofTensorEquivalence e⟩

theorem morita_of_two (two : GoldenRatio.HasRankTwoModule P) :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ P C := by
  obtain ⟨M,rank,_⟩ := p.hecke_partner seven two
  exact ⟨M.carrier,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    exactAction M,(p.theorem3_1 seven H universal M).mpr rank⟩

variable (six : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Transport i.rep))

include six

theorem morita_of_cells : AreCategoricallyMoritaEquivalent.{0,0} ℂ P C :=
  p.morita_of_two seven H universal (p.exceptional_two (p.exceptional_iff.mp seven)
    fun i d => (six i d).map AlgebraX6.Transport.cells)

variable {F : C ⥤ C} [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    {s : Diagram.Involution F} (swap : H.Reverses F)
    (ext : Diagram.Crossed s E) (center : Diagram.ExtensionCenter E)

include swap ext center

/-- The two Morita classes and the counts of Theorem 1.1, including
the seven simple dimension lists and invertible counts of Table 1. -/
theorem theorem1_1_of_data
    (five : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 3 + 6*φ →
      Nonempty (AlgebraX5.Transport i.rep))
    (paths : RankTen.Path.Presentation H.e H.unit) :
    Classification C ∧ moritaClass ℂ P = moritaClass ℂ C ∧ Nat.card (moritaClass ℂ P) = 7 := by
  have b := p.morita_of_cells seven H universal six
  obtain ⟨h,M,_,hm,⟨t⟩⟩ := p.comparison_at_two H b seven
  have a : X5Presentations M := by
    let := finite_model M
    let := mixedFusion M
    let := (mixedFusion M).rigid
    exact AlgebraX5.transport t.reverseEquivalence fun i d => (five i d).map AlgebraX5.Transport.cells
  have result := h.classification_of_cells H swap ext center hm a
    (RankTen.Path.cells H.e H.unit H.fusion paths)
  exact ⟨result,b.moritaClass_eq,by rw [b.moritaClass_eq,result.seven]⟩

omit p seven six in
/-- The three conclusions of Theorem 1.2 from the exceptional and
diagram data. The odd bimodule is only used for the last conclusion. -/
theorem theorem1_2_of_data (A B : FusionModel.{0,0,0} ℂ)
    (a : HeckeCenter A.carrier) (r : NoncommutativeSeven A.carrier)
    (conn : ∀ i : SimpleClass A.carrier, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Transport i.rep))
    (odd : AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier B.carrier)
    (q : NoncommutativeSeven B.carrier) :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier C ∧ HaveEquivalentCenters ℂ A.carrier C ∧
    ∃ e : A.carrier ≌ B.carrier, e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  have b := a.morita_of_cells r H universal conn
  obtain ⟨h,M,_,hm,⟨t⟩⟩ := a.comparison_at_two H b r
  exact ⟨b,b.equivalentCenters,h.even_parts H swap ext center hm A B t odd q.1 q.2⟩

end CatLib.MoritaClassification.HeckeCenter
