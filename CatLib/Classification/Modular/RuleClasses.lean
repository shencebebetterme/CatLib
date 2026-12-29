/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:22 +08:00
-/
module

public import CatLib.Classification.Modular.RankClasses
public import CatLib.Classification.RuleClasses

/-!
# Decomposition of rank classes by fusion rules

An exhaustive list of pairwise distinct fusion rules at a fixed rank
decomposes the actual quotient of nondegenerate braided categories,
or of modular ribbon categories, as the disjoint union of the row
quotients. The list may include unrealizable rules. No labeling of
the simple objects is retained in the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v

namespace BraidedRankModel.Nondegenerate
open FusionTable.BraidedRealization
variable {n : ℕ} {ι : Type*} (rows : ι → Entry)
    (rank : ∀ i, (rows i).rank = n)

/-- Count nondegenerate braidings, including categories with no chosen
ribbon. The covering hypothesis refers only to fusion tables. -/
def classesEquiv (sep : Entry.Separated rows)
    (cover : ∀ P : BraidedRankModel.Nondegenerate.{u,v} n,
      ∃ i, Relabels (categoryRule ℂ P.val.carrier) (rows i).table) :
    Classes.{u,v} n ≃ Σ i, Quotient (nondegenerateSetoid.{u,v} (rows i).laws) := by
  let f : ∀ i, BraidedRealization.Nondegenerate.{u,v} (rows i).laws →
      BraidedRankModel.Nondegenerate.{u,v} n := fun i P =>
    ⟨{ carrier := P.val.C
       braided := BraidedFusionCategory.ofExisting ℂ P.val.C
       rank := (Nat.card_congr P.val.labels.symm).trans ((Nat.card_fin _).trans (rank i)) },
      P.property⟩
  apply quotientEquivSigma _ _ f (fun _ _ _ => Iff.rfl)
  · rintro i j P Q ⟨E⟩
    exact sep i j (Entry.relabels_of_braided P.val Q.val E)
  · intro P
    obtain ⟨i,t⟩ := cover P
    let := SimpleClass.fintype ℂ P.val.carrier
    obtain ⟨d⟩ := (categorification_iff_relabels ℂ (rows i).laws).mpr t
    exact ⟨i,⟨{ C := P.val.carrier, identification := d },P.property⟩,
      ⟨LinearBraidedEquivalence.refl⟩⟩

include rank in
theorem card_eq_sum [Fintype ι] (sep : Entry.Separated rows)
    (cover : ∀ P : BraidedRankModel.Nondegenerate.{u,v} n,
      ∃ i, Relabels (categoryRule ℂ P.val.carrier) (rows i).table) :
    Nat.card (Classes.{u,v} n) =
      ∑ i, Nat.card (Quotient (nondegenerateSetoid.{u,v} (rows i).laws)) := by
  let : ∀ i, Finite (Quotient (nondegenerateSetoid.{u,v} (rows i).laws)) :=
    fun i => finite_nondegenerate _
  exact (Nat.card_congr (classesEquiv rows rank sep cover)).trans Nat.card_sigma

end BraidedRankModel.Nondegenerate


namespace FusionTable.RibbonRealization
variable {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

/-- If each nondegenerate realization admits a ribbon, forgetting which
one was chosen identifies the two braided quotients for this fusion rule. -/
def underlyingBraidedEquiv
    (existsRibbon : ∀ P : BraidedRealization.Nondegenerate.{u,v} h,
      Nonempty (RibbonStructure P.val.C)) :
    Quotient (underlyingBraidedSetoid.{u,v} h) ≃
      Quotient (BraidedRealization.nondegenerateSetoid.{u,v} h) := by
  let f : Modular.{u,v} h → BraidedRealization.Nondegenerate.{u,v} h := fun P =>
    ⟨P.val.toBraidedRealization,by
      let := BraidedFusionCategory.ofExisting ℂ P.val.C
      exact P.val.ribbon.isMugerNondegenerate_of_isModular ℂ P.property⟩
  apply quotientEquivOfCover _ _ f (fun _ _ => Iff.rfl)
  intro P
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  obtain ⟨r⟩ := existsRibbon P
  exact ⟨⟨⟨P.val,r⟩,r.isModular_of_isMugerNondegenerate ℂ P.property⟩,
    ⟨LinearBraidedEquivalence.refl⟩⟩

end FusionTable.RibbonRealization

namespace ModularRankModel
open FusionTable.RibbonRealization
variable {n : ℕ} {ι : Type*} (rows : ι → Entry)
    (rank : ∀ i, (rows i).rank = n)

/-- A modular realization regarded solely as a model of the given rank. -/
def ofRow (i : ι) (P : RibbonRealization.Modular.{u,0} (rows i).laws) :
    ModularRankModel.{u} n := by
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  let := PremodularCategory.ofRibbon ℂ P.val.ribbon
  exact { carrier := P.val.C
          modular := ModularFusionCategory.ofModular ℂ P.property
          numbering := (finCongr (rank i).symm).trans P.val.labels }

include rank in
theorem covered
    (cover : ∀ P : ModularRankModel.{u} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table) (P : ModularRankModel.{u} n) :
    ∃ i Q, (ribbonSetoid n).r (ofRow rows rank i Q) P := by
  obtain ⟨i,t⟩ := cover P
  let := SimpleClass.fintype ℂ P.carrier
  obtain ⟨d⟩ := (categorification_iff_relabels ℂ (rows i).laws).mpr t
  exact ⟨i,⟨{ C := P.carrier, identification := d, ribbon := P.twist },P.modular.modular⟩,
    RibbonStructure.EquivalentOver.refl ℂ P.twist⟩

/-- The analogous decomposition preserving both the braiding and twist. -/
def classesEquiv (sep : Entry.Separated rows)
    (cover : ∀ P : ModularRankModel.{u} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table) :
    Classes.{u} n ≃ Σ i, Quotient (modularSetoid.{u,0} (rows i).laws) := by
  refine quotientEquivSigma _ _ (ofRow rows rank) (fun _ _ _ => Iff.rfl) ?_ (covered rows rank cover)
  rintro i j P Q ⟨E,_⟩
  exact sep i j (Entry.relabels_of_braided P.val.toBraidedRealization Q.val.toBraidedRealization E)

/-- Classify the very same modular categories up to linear braided equivalence. -/
def braidedClassesEquiv (sep : Entry.Separated rows)
    (cover : ∀ P : ModularRankModel.{u} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table) :
    BraidedClasses.{u} n ≃ Σ i, Quotient (RibbonRealization.underlyingBraidedSetoid.{u,0}
      (rows i).laws) := by
  apply quotientEquivSigma _ _ (ofRow rows rank) (fun _ _ _ => Iff.rfl)
  · rintro i j P Q ⟨E⟩
    exact sep i j (Entry.relabels_of_braided P.val.toBraidedRealization Q.val.toBraidedRealization E)
  · intro P
    obtain ⟨i,Q,E,_⟩ := covered rows rank cover P
    exact ⟨i,Q,⟨E⟩⟩

include rank in
theorem card_braided_eq_sum [Fintype ι] (sep : Entry.Separated rows)
    (cover : ∀ P : ModularRankModel.{u} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table) :
    Nat.card (BraidedClasses.{u} n) =
      ∑ i, Nat.card (Quotient (RibbonRealization.underlyingBraidedSetoid.{u,0} (rows i).laws)) := by
  let : ∀ i, Finite (Quotient (RibbonRealization.underlyingBraidedSetoid.{u,0} (rows i).laws)) :=
    fun _ => finite_underlyingBraided _
  exact (Nat.card_congr (braidedClassesEquiv rows rank sep cover)).trans Nat.card_sigma

include rank in
theorem card_eq_sum [Fintype ι] (sep : Entry.Separated rows)
    (cover : ∀ P : ModularRankModel.{u} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table) :
    Nat.card (Classes.{u} n) =
      ∑ i, Nat.card (Quotient (modularSetoid.{u,0} (rows i).laws)) := by
  let : ∀ i, Finite (Quotient (modularSetoid.{u,0} (rows i).laws)) := fun i => finite_modular _
  exact (Nat.card_congr (classesEquiv rows rank sep cover)).trans Nat.card_sigma

end ModularRankModel
end CatLib
