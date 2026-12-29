/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:00:55 +08:00
-/
module

public import CatLib.Classification.Modular.SuperWittRanks
public import CatLib.Classification.RankFive.BraidedExistence
public import CatLib.FusionCategory.SuperWitt.FieldComparison

/-! # Ribbon and Witt classes by rank over algebraically closed fields

The simultaneous scalar comparison respects the full set of ordinary
and superized classes of each rank. Here the representative is required
to admit a ribbon structure. In ranks at most five this hypothesis is
automatic, even for the original braiding in the original universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- Every braiding at rank at most five admits a ribbon structure. -/
theorem ribbon_of_rank_le_five_over {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (h : Nat.card (SimpleClass C) ≤ 5) : Nonempty (RibbonStructure C) := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨D,c,b,⟨e⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  obtain ⟨r⟩ := ribbon_of_rank_le_five (C:=D) ((Nat.card_congr e.labels.symm).le.trans h)
  exact ⟨e.ribbonEquiv.symm r⟩

/-- Classes represented by nondegenerate ribbon categories of precisely this rank. -/
def wittAtOver (n : ℕ) : Set (WittGroup k) :=
  {x | ∃ X : Model k, classOf X = x ∧ Nat.card (SimpleClass X.C) = n ∧ Nonempty (RibbonStructure X.C)}

def superWittAtOver (n : ℕ) : Set (SuperWittGroup k) :=
  SuperWitt.baseChange k '' wittAtOver k n

variable {n : ℕ}

theorem fieldComparison_wittAt (x : WittGroup k) :
    fieldComparison k x ∈ wittAt n ↔ x ∈ wittAtOver k n := by
  constructor
  · intro h
    obtain ⟨P,e⟩ := mem_wittAt_iff.mp h
    let Y : Model ℂ := RibbonStructure.IsModular.nondegenerateModel (r:=P.twist) P.modular.modular
    have u : classOf Y = fieldComparison k x :=
      (NondegenerateBraidedFusion.wittClass_model Y).symm.trans e
    exact ⟨Y.overField k,(fieldComparison k).injective ((Y.overField_class k).trans u),
      (Y.overField_rank k).trans P.rank_eq,⟨Y.overFieldRibbons k P.twist⟩⟩
  rintro ⟨X,rfl,a,⟨r⟩⟩
  rw [← X.complexRepresentative_class]
  exact model_mem_wittAt (X:=X.complexRepresentative) (X.complexRepresentativeRibbons r)
    (X.complexRepresentative_rank.trans a)

theorem fieldComparison_superWittAt (x : SuperWittGroup k) :
    SuperWitt.fieldComparison k x ∈ superWittAt n ↔ x ∈ superWittAtOver k n :=
  SuperWitt.fieldComparison_image k (fieldComparison_wittAt k) x

def wittAtComparison (n : ℕ) : wittAtOver k n ≃ wittAt n :=
  Equiv.subtypeEquiv (fieldComparison k).toEquiv fun x => (fieldComparison_wittAt k x).symm

def superWittAtComparison (n : ℕ) : superWittAtOver k n ≃ superWittAt n :=
  Equiv.subtypeEquiv (SuperWitt.fieldComparison k).toEquiv
    fun x => (fieldComparison_superWittAt k x).symm

theorem witt_counts_over :
    Nat.card (wittAtOver k 2) = 6 ∧ Nat.card (wittAtOver k 3) = 16 ∧
    Nat.card (wittAtOver k 4) = 30 ∧ Nat.card (wittAtOver k 5) = 20 := by
  simp only [Nat.card_congr (wittAtComparison k _)]
  exact witt_counts_by_rank

theorem super_counts_over :
    Nat.card (superWittAtOver k 2) = 5 ∧ Nat.card (superWittAtOver k 3) = 9 ∧
    Nat.card (superWittAtOver k 4) = 19 ∧ Nat.card (superWittAtOver k 5) = 20 := by
  simp only [Nat.card_congr (superWittAtComparison k _)]
  exact super_counts_by_rank

theorem mem_wittAtOver_iff {x : WittGroup k} (hi : n ≤ 5) :
    x ∈ wittAtOver k n ↔ ∃ X : Model k, classOf X = x ∧ Nat.card (SimpleClass X.C) = n := by
  refine ⟨fun ⟨X,p,h,_⟩ => ⟨X,p,h⟩,?_⟩
  rintro ⟨X,p,h⟩
  exact ⟨X,p,h,ribbon_of_rank_le_five_over k (h.le.trans hi)⟩

/-- Apply the result to actual categories of arbitrary size. -/
theorem mem_wittAtOver (X : NondegenerateBraidedFusion k)
    (h : Nat.card (SimpleClass X.C) = n) (hi : n ≤ 5) : X.wittClass ∈ wittAtOver k n := by
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  exact (mem_wittAtOver_iff k hi).mpr ⟨M,(X.wittClass_eq (M:=M) E).symm,
    (Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans h⟩

end CatLib.LowRankModular
