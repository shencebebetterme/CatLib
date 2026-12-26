/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:39:15 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedBound

/-! # Rank finiteness for complex braided fusion categories

The argument combines the centralizer estimate, sphericalization, modular
rank finiteness, and Ocneanu rigidity. A tensor representative supports only
finitely many braidings, and each braiding supports only finitely many ribbon
structures. This gives both the braided and the ribbon versions of
quantum-topology R226 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

namespace LinearBraidedEquivalence

variable (k : Type*) [Field k] {I : Type w} (C : I → Type u)
  [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)]

/-- Identify two members when there is a linear braided tensor equivalence. -/
def familySetoid : Setoid I where
  r i j := Nonempty (LinearBraidedEquivalence k (C i) (C j))
  iseqv := ⟨fun _ => ⟨refl⟩, fun ⟨F⟩ => ⟨F.symm⟩, fun ⟨F⟩ ⟨G⟩ => ⟨F.trans G⟩⟩

/-- Refine tensor representatives to braided representatives by pulling back
the braiding. Each new representative is chosen in the original family. -/
theorem finite_family_of_tensor_representatives [IsAlgClosed k] (T : Finset I)
    (cover : ∀ i, ∃ j ∈ T, ∃ F : C j ≌ C i, F.functor.Linear k ∧ Nonempty F.functor.Monoidal) :
    ∃ S : Finset I, ∀ i, ∃ j ∈ S, Nonempty (LinearBraidedEquivalence k (C j) (C i)) := by
  classical
  let A := Σ j : T, BraidedCategory (C j)
  let : ∀ j : T, Finite (BraidedCategory (C j)) := fun _ => finite_braidings k _
  have : Finite A := inferInstanceAs (Finite (Σ j : T, BraidedCategory (C j)))
  let R (a : A) (i : I) : Prop :=
    letI := a.2
    Nonempty (LinearBraidedEquivalence k (C a.1) (C i))
  have hall (i : I) : ∃ a, R a i := by
    obtain ⟨j,hj,F,lin,⟨mon⟩⟩ := cover i
    obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice F.functor
    let G : LinearBraidedEquivalence k (C j) (C i) :=
      { equiv := F
        braided := br
        linear := lin
        additive := Functor.additive_of_preserves_binary_products F.functor }
    exact ⟨⟨⟨j,hj⟩,b⟩,⟨G⟩⟩
  refine finite_representatives_of_finite_cover R _ hall ?_
  rintro a j i ⟨F⟩ ⟨G⟩
  let := a.2
  exact ⟨F.symm.trans G⟩

end LinearBraidedEquivalence

section Dimension
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {I : Type w} (C : I → Type u)
  [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)]

/-- A common upper bound on FP dimensions is equivalent to finiteness
up to linear braided equivalence. -/
theorem finite_braided_quotient_iff_bounded_dimension :
    Finite (Quotient (LinearBraidedEquivalence.familySetoid k C)) ↔
      ∃ D : ℝ, ∀ i, fusionGlobalFPDim (C := C i) k ≤ D := by
  constructor
  · intro h
    let Q := LinearBraidedEquivalence.familySetoid k C
    let dim (q : Quotient Q) := fusionGlobalFPDim (C := C q.out) k
    obtain ⟨D,hd⟩ := (Set.finite_range dim).bddAbove
    refine ⟨D,fun i => ?_⟩
    let q := Quotient.mk Q i
    obtain ⟨F⟩ : Nonempty (LinearBraidedEquivalence k (C q.out) (C i)) :=
      Quotient.exact (Quotient.out_eq q)
    rw [← fusionGlobalFPDim_equivalence k F.equiv]
    exact hd (Set.mem_range_self q)
  · rintro ⟨D,h⟩
    obtain ⟨T,ht⟩ := finite_tensor_family_of_bounded_dimension k C h
    exact (finite_quotient_iff_finite_representatives _).mpr
      (LinearBraidedEquivalence.finite_family_of_tensor_representatives k C T ht)

end Dimension

section Rank
variable {n : ℕ} {I : Type w} (C : I → Type u)
    [∀ i, Category.{v} (C i)] [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n)
include hr

/-- Rank finiteness up to braided equivalence, for a family of possibly
different ranks. -/
theorem finite_braided_quotient_of_rank_le :
    Finite (Quotient (LinearBraidedEquivalence.familySetoid ℂ C)) :=
  (finite_braided_quotient_iff_bounded_dimension ℂ C).mpr
    ⟨braidedFPDimBound n, fun i => braided_globalFPDim_le_of_rank_le (hr i)⟩

theorem finite_braided_family_of_rank_le :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, Nonempty (LinearBraidedEquivalence ℂ (C j) (C i)) :=
  (finite_quotient_iff_finite_representatives _).mp (finite_braided_quotient_of_rank_le C hr)

variable {C} (r : ∀ i, RibbonStructure (C i))
omit hr

/-- No nondegeneracy hypothesis is needed for finiteness of ribbon classes. -/
theorem finite_ribbon_quotient_of_rank_le (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  (finite_ribbon_quotient_iff_bounded_dimension ℂ r).mpr
    ⟨braidedFPDimBound n, fun i => braided_globalFPDim_le_of_rank_le (hr i)⟩

theorem finite_ribbon_family_of_rank_le (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  (finite_quotient_iff_finite_representatives _).mp (finite_ribbon_quotient_of_rank_le r hr)

end Rank

/-- All braided fusion categories of rank n, in fixed universes. -/
structure BraidedRankModel (n : ℕ) (k : Type := ℂ) [Field k] where
  carrier : Type u
  [category : Category.{v} carrier]
  [braided : BraidedFusionCategory k carrier]
  rank : Nat.card (SimpleClass carrier) = n

attribute [instance] BraidedRankModel.category BraidedRankModel.braided

namespace BraidedRankModel

def braidedSetoid (n : ℕ) (k : Type := ℂ) [Field k] : Setoid (BraidedRankModel.{u,v} n k) :=
  LinearBraidedEquivalence.familySetoid k (fun X => X.carrier)

/-- **Braided rank finiteness.** The set of all equivalence classes at
a prescribed rank is finite. -/
theorem finite (n : ℕ) : Finite (Quotient (braidedSetoid.{u,v} n)) :=
  finite_braided_quotient_of_rank_le (fun X : BraidedRankModel.{u,v} n => X.carrier)
    (n := n) (fun X => X.rank.le)

end BraidedRankModel
end CatLib
