/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:19:53 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.Classification.RankFive.AdjointEightComparison
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.NumberTheory.PrimitiveAutomorphism
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # The four braided and ribbon classes of the adjoint level-eight rule

A primitive fifth root labels an actual Galois conjugate of the even SU(2)
category. Equivalences need not respect the chosen numbering of simple
objects. The unique full square supplies a distinguished twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open CategoryTheory MonoidalCategory FusionCenter FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

abbrev laws := table_laws .adjointSU2Level8
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ laws
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ laws
abbrev braidedRel : Setoid BraidedModel := BraidedRealization.braidedSetoid ℂ _
abbrev ribbonRel : Setoid RibbonModel := RibbonRealization.ribbonSetoid ℂ _

@[instance_reducible] def canonicalRibbon (M : BraidedModel) : RibbonStructure M.C :=
  (LowRankModular.ribbon_of_rank_le_five
    ((Nat.card_congr M.labels.symm).trans (Nat.card_fin 5)).le).some

def braidedInvariant (M : BraidedModel) : ℂ := twistScalar ℂ (canonicalRibbon M) (M.labels 2)
def ribbonInvariant (M : RibbonModel) : ℂ := twistScalar ℂ M.ribbon (M.labels 2)

theorem braidedInvariant_forget (M : RibbonModel) :
    braidedInvariant M.toBraidedRealization = ribbonInvariant M := by
  let := unique_pivot M.table_eq
  exact congrArg (fun t => twistScalar ℂ t (M.labels 2))
    ((RibbonStructure.subsingleton_of_unique_pivot M.C).elim _ _)

def model (σ : ℂ ≃+* ℂ) : RibbonModel := adjointEight.conjugate σ

theorem model_twist (σ : ℂ ≃+* ℂ) :
    ribbonInvariant (model σ) = σ (ribbonInvariant adjointEight) :=
  adjointEight.conjugate_twistScalar σ 2

theorem realizes {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ribbonInvariant (model σ.toRingEquiv) = z := by
  obtain ⟨σ,hσ⟩ := (primitive adjointEight.table_eq adjointEight.ribbon).exists_aut hz
  exact ⟨σ,(model_twist _).trans hσ⟩

/-- Classification without any bound on the universes of the input category. -/
theorem ribbon_model {A : Type*} [Category* A] [FusionCategory ℂ A] [BraidedCategory A]
    {e : Fin 5 ≃ SimpleClass A} (h : categoryTable ℂ e = table .adjointSU2Level8)
    (r : RibbonStructure A) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsRibbonEquivalent ℂ r.θ (model σ.toRingEquiv).ribbon.θ := by
  obtain ⟨σ,u⟩ := realizes (primitive h r)
  exact ⟨σ,(ribbon_iff h (model σ.toRingEquiv).table_eq r _).mpr u.symm⟩

theorem ribbon_classification :
    ClassifiedBy ribbonRel ribbonInvariant (fun z => IsPrimitiveRoot z 5) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,p⟩ := realizes h
      exact ⟨_,p⟩
    rintro ⟨M,rfl⟩
    exact primitive M.table_eq M.ribbon
  equiv_iff P Q := (RibbonRealization.ribbonSetoid_iff P Q).trans
    (ribbon_iff P.table_eq Q.table_eq P.ribbon Q.ribbon)

theorem braided_classification :
    ClassifiedBy braidedRel braidedInvariant (fun z => IsPrimitiveRoot z 5) := by
  apply ribbon_classification.descend RibbonRealization.toBraidedRealization _ braidedInvariant_forget
  · intro P Q
    let := unique_pivot P.table_eq
    exact (BraidedRealization.braidedSetoid_iff P.toBraidedRealization Q.toBraidedRealization).trans
      ((P.ribbon.ribbon_iff_braided_of_unique_pivot ℂ Q.ribbon).symm.trans
        (RibbonRealization.ribbonSetoid_iff P Q).symm)
  intro B
  exact ⟨⟨B,canonicalRibbon B⟩,rfl⟩

theorem card_braided : Nat.card (Quotient braidedRel) = 4 :=
  (Nat.card_congr braided_classification.classesEquiv).trans
    ((Complex.natCard_isPrimitiveRoot 5).trans (by decide))

theorem card_ribbon : Nat.card (Quotient ribbonRel) = 4 :=
  (Nat.card_congr ribbon_classification.classesEquiv).trans
    ((Complex.natCard_isPrimitiveRoot 5).trans (by decide))

end CatLib.RankFive.AdjointEight
