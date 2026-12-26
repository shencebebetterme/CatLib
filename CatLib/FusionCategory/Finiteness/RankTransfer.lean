/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:43:44 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedComparison
public import CatLib.FusionCategory.Finiteness.BraidedRank
public import CatLib.FusionCategory.Finiteness.TensorClasses
public import CatLib.FusionCategory.Grading.PrimePowerTransfer

/-! # Rank finiteness in characteristic zero

Realize the numbered fusion table, and the braiding when present, over ℂ.
The rank and global FP dimension are unchanged. The bound obtained over ℂ
therefore applies over the original field, whether or not the whole field
embeds into ℂ. Rigidity and the finite choice of braidings are applied over
that original field (quantum-topology R221 and R226, 4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
universe u v w
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

section Single
variable {C : Type u} [Category.{v} C] [FusionCategory k C]

/-- The weakly integral bound is uniform over all ground fields in
characteristic zero. -/
theorem weaklyIntegral_globalFPDim_le_of_rank_le_over
    (hw : IsWeaklyIntegralFusion (C := C) k) (hr : Nat.card (SimpleClass C) ≤ n) :
    fusionGlobalFPDim (C := C) k ≤ weaklyIntegralDimensionBound n := by
  obtain ⟨D,cat,fus,e,_,_,dim,_⟩ := FusionCategory.exists_complex_simpleClasses k C
  rw [dim]
  apply weaklyIntegral_globalFPDim_le_of_rank_le
  · unfold IsWeaklyIntegralFusion at *
    rwa [← dim]
  · rwa [← Nat.card_congr e]

variable [BraidedCategory C]

/-- A braided complex model preserving rank and FP dimension, including for
arbitrary Hom universes. The label equivalence is recorded explicitly. -/
theorem exists_complex_braided_dimensions :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D),
      Nonempty (SimpleClass C ≃ SimpleClass D) ∧
        fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) ℂ := by
  obtain ⟨M,cat,fus,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := e.inverseMonoidal
  obtain ⟨b,-⟩ := exists_braidingChoice e.inverse
  let := BraidedFusionCategory.ofExisting k M
  obtain ⟨D,cat',fus',⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k M
  let := Functor.additive_of_preserves_binary_products e.functor
  exact ⟨D,cat',fus',⟨(SimpleClass.equivOfEquivalence e).trans r.labels⟩,
    (fusionGlobalFPDim_equivalence k e).trans r.globalFPDim⟩

theorem braided_globalFPDim_mem_candidates_over (hr : Nat.card (SimpleClass C) ≤ n) :
    fusionGlobalFPDim (C := C) k ∈ braidedFPDimCandidates n := by
  obtain ⟨D,cat,fus,⟨e⟩,dim⟩ := exists_complex_braided_dimensions (C := C) k
  rw [dim]
  exact braided_globalFPDim_mem_candidates (by rwa [← Nat.card_congr e])

theorem braided_globalFPDim_le_of_rank_le_over (hr : Nat.card (SimpleClass C) ≤ n) :
    fusionGlobalFPDim (C := C) k ≤ braidedFPDimBound n :=
  le_csSup (braidedFPDimCandidates_finite n).bddAbove
    (braided_globalFPDim_mem_candidates_over k hr)

end Single

section Family
variable {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)]
  [∀ i, FusionCategory k (C i)]

/-- Weak integrality needs no braiding. -/
theorem finite_weaklyIntegral_tensor_family_over
    (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) k)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_bounded_dimension k C fun i =>
    weaklyIntegral_globalFPDim_le_of_rank_le_over k (hw i) (hr i)

variable [∀ i, BraidedCategory (C i)]

theorem finite_braided_dimensions_of_rank_le_over
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    (Set.range fun i => fusionGlobalFPDim (C := C i) k).Finite := by
  apply (braidedFPDimCandidates_finite n).subset
  rintro _ ⟨i,rfl⟩
  exact braided_globalFPDim_mem_candidates_over k (hr i)

/-- Rank finiteness up to k-linear braided equivalence. -/
theorem finite_braided_quotient_of_rank_le_over (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    Finite (Quotient (LinearBraidedEquivalence.familySetoid k C)) :=
  (finite_braided_quotient_iff_bounded_dimension k C).mpr
    ⟨braidedFPDimBound n, fun i => braided_globalFPDim_le_of_rank_le_over k (hr i)⟩

theorem finite_braided_family_of_rank_le_over (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, Nonempty (LinearBraidedEquivalence k (C j) (C i)) :=
  (finite_quotient_iff_finite_representatives _).mp (finite_braided_quotient_of_rank_le_over k C hr)

variable {C} (r : ∀ i, RibbonStructure (C i))

theorem finite_ribbon_quotient_of_rank_le_over (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    Finite (Quotient (RibbonStructure.familySetoid k r)) :=
  (finite_ribbon_quotient_iff_bounded_dimension k r).mpr
    ⟨braidedFPDimBound n, fun i => braided_globalFPDim_le_of_rank_le_over k (hr i)⟩

theorem finite_ribbon_family_of_rank_le_over (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver k (r j) (r i) :=
  (finite_quotient_iff_finite_representatives _).mp (finite_ribbon_quotient_of_rank_le_over k r hr)

end Family

/-- The admissible category models for the weakly integral problem. -/
def weaklyIntegralRankSetoid (n : ℕ) :
    Setoid {X : FusionModel.{u,v,0} k // IsWeaklyIntegralFusion (C := X.carrier) k ∧
      Nat.card (SimpleClass X.carrier) ≤ n} :=
  Setoid.comap Subtype.val (FusionModel.tensorSetoid k)

theorem finite_weaklyIntegral_quotient_over (n : ℕ) :
    Finite (Quotient (weaklyIntegralRankSetoid.{u,v} k n)) := by
  apply (finite_quotient_iff_finite_representatives _).mpr
  let I := {X : FusionModel.{u,v,0} k // IsWeaklyIntegralFusion (C := X.carrier) k ∧
    Nat.card (SimpleClass X.carrier) ≤ n}
  exact finite_weaklyIntegral_tensor_family_over k (fun X : I => X.val.carrier)
    (fun X => X.property.1) (n := n) (fun X => X.property.2)

/-- The bound precedes the choice of categories. It depends on the rank
bound and field, and the tensor equivalence is linear over that field. -/
theorem exists_bound_weaklyIntegral (n : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)], (∀ i, Nat.card (SimpleClass (C i)) ≤ n) →
      (∀ i, IsWeaklyIntegralFusion (C := C i) k) →
      ∃ i j, i ≠ j ∧ ∃ E : C i ≌ C j, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨N,hN⟩ := exists_bound_of_finite_quotient _ (finite_weaklyIntegral_quotient_over.{u,v} k n)
  refine ⟨N,fun C _ _ hr hw => ?_⟩
  exact hN (fun i => ⟨{carrier := C i}, hw i, hr i⟩)

namespace BraidedRankModel

theorem finite_over (n : ℕ) : Finite (Quotient (braidedSetoid.{u,v} n k)) :=
  finite_braided_quotient_of_rank_le_over k (fun X : BraidedRankModel.{u,v} n k => X.carrier)
    (n := n) (fun X => X.rank.le)

/-- The uniform, fixed-rank formulation of braided rank finiteness. -/
theorem exists_bound (n : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)],
      (∀ i, Nat.card (SimpleClass (C i)) = n) →
      ∃ i j, i ≠ j ∧ Nonempty (LinearBraidedEquivalence k (C i) (C j)) := by
  obtain ⟨N,hN⟩ := exists_bound_of_finite_quotient _ (finite_over.{u,v} k n)
  refine ⟨N,fun C _ _ _ hr => ?_⟩
  exact hN (fun i => {carrier := C i, braided := BraidedFusionCategory.ofExisting k _, rank := hr i})

end BraidedRankModel
end CatLib
