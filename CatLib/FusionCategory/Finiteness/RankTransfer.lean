/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:43:44 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.CountableForm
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
universe u v w z
set_option backward.isDefEq.respectTransparency false

variable (k : Type z) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

section WeaklyIntegral

set_option maxHeartbeats 1500000 in
private theorem weaklyIntegral_bound_standard {C : Type (z+1)} [Category.{z} C]
    [FusionCategory k C]
    (hw : IsWeaklyIntegralFusion (C := C) k) (hr : Nat.card (SimpleClass C) ≤ n) :
    fusionGlobalFPDim (C := C) k ≤ weaklyIntegralDimensionBound n := by
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k C
  let K := algebraicClosure ℚ k
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let : Countable K := by
    change Set.Countable (algebraicClosure ℚ k : Set k)
    exact (Algebraic.countable ℚ k).mono fun _ h => mem_algebraicClosure_iff.mp h
  let h := P.definedOver_algebraicClosure
  let := h.fusion
  obtain ⟨a,_,dim⟩ := h.labels_globalFPDim
  obtain ⟨L,field,zero,closed,⟨f⟩⟩ := FusionCategory.exists_small_fieldEquiv K
  let := FusionCategory.reindexField K (Semisimple.Framed K C) f
  obtain ⟨D,cat,fus,e,_,_,dim',_⟩ :=
    FusionCategory.exists_complex_simpleClasses L (Semisimple.Framed K C)
  have eq := dim.trans dim'
  rw [eq]
  apply weaklyIntegral_globalFPDim_le_of_rank_le
  · unfold IsWeaklyIntegralFusion at *
    rwa [← eq]
  · rwa [← Nat.card_congr (a.trans e)]

variable {C : Type u} [Category.{v} C] [FusionCategory k C]

/-- The weakly integral bound is uniform over all ground fields in
characteristic zero. -/
theorem weaklyIntegral_globalFPDim_le_of_rank_le_over
    (hw : IsWeaklyIntegralFusion (C := C) k) (hr : Nat.card (SimpleClass C) ≤ n) :
    fusionGlobalFPDim (C := C) k ≤ weaklyIntegralDimensionBound n := by
  obtain ⟨M,cat,fus,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := Functor.additive_of_preserves_binary_products e.functor
  rw [fusionGlobalFPDim_equivalence k e]
  apply weaklyIntegral_bound_standard
  · unfold IsWeaklyIntegralFusion at *
    rwa [← fusionGlobalFPDim_equivalence k e]
  · rwa [← Nat.card_congr (SimpleClass.equivOfEquivalence e)]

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

/-- The admissible category models for the weakly integral problem. -/
def weaklyIntegralRankSetoid (n : ℕ) :
    Setoid {X : FusionModel.{u,v,z} k // IsWeaklyIntegralFusion (C := X.carrier) k ∧
      Nat.card (SimpleClass X.carrier) ≤ n} :=
  Setoid.comap Subtype.val (FusionModel.tensorSetoid k)

theorem finite_weaklyIntegral_quotient_over (n : ℕ) :
    Finite (Quotient (weaklyIntegralRankSetoid.{u,v} k n)) := by
  apply (finite_quotient_iff_finite_representatives _).mpr
  let I := {X : FusionModel.{u,v,z} k // IsWeaklyIntegralFusion (C := X.carrier) k ∧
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

end WeaklyIntegral

section Single
variable {C : Type u} [Category.{v} C] [FusionCategory k C]

variable [BraidedCategory C]

private theorem complex_braided_small (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    {C : Type*} [Category* C] [FusionCategory K C] [BraidedCategory C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D),
      Nonempty (SimpleClass C ≃ SimpleClass D) ∧
        fusionGlobalFPDim (C := C) K = fusionGlobalFPDim (C := D) ℂ := by
  obtain ⟨M,cat,fus,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model K C
  let := e.inverseMonoidal
  obtain ⟨b,-⟩ := exists_braidingChoice e.inverse
  let := BraidedFusionCategory.ofExisting K M
  obtain ⟨D,cat',fus',⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form K M
  let := Functor.additive_of_preserves_binary_products e.functor
  exact ⟨D,cat',fus',⟨(SimpleClass.equivOfEquivalence e).trans r.labels⟩,
    (fusionGlobalFPDim_equivalence K e).trans r.globalFPDim⟩

set_option maxHeartbeats 1800000 in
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
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k M
  obtain ⟨S,h⟩ := P.eventually_braidedOver.exists
  let K := fieldOfEntries S
  let : BraidedFusionCategory K (Semisimple.Framed K M) := h.braidedFusion
  let br : BraidedCategory (Semisimple.Framed K M) := inferInstance
  obtain ⟨a,_,dim⟩ := h.toDefinedOver.labels_globalFPDim
  obtain ⟨L,field,zero,closed,⟨f⟩⟩ := FusionCategory.exists_small_fieldEquiv K
  let := FusionCategory.reindexField K (Semisimple.Framed K M) f
  obtain ⟨D,cat',fus',⟨r⟩,dim'⟩ := complex_braided_small L (C := Semisimple.Framed K M)
  let := Functor.additive_of_preserves_binary_products e.functor
  exact ⟨D,cat',fus',⟨(SimpleClass.equivOfEquivalence e).trans (a.trans r)⟩,
    (fusionGlobalFPDim_equivalence k e).trans (dim.trans dim')⟩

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

namespace BraidedRankModel

theorem finite_over (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) : Finite (Quotient (braidedSetoid.{u,v} n k)) :=
  finite_braided_quotient_of_rank_le_over k (fun X : BraidedRankModel.{u,v} n k => X.carrier)
    (n := n) (fun X => X.rank.le)

/-- Uniform rank finiteness for braided fusion categories over a field
in any universe. The index bound depends only on the rank bound and field. -/
theorem exists_bound_of_rank_le (n : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)],
      (∀ i, Nat.card (SimpleClass (C i)) ≤ n) →
      ∃ i j, i ≠ j ∧ Nonempty (LinearBraidedEquivalence k (C i) (C j)) := by
  let I := Σ M : {M : FusionModel.{u,v,z} k // Nat.card (SimpleClass M.carrier) ≤ n},
    BraidedCategory M.val.carrier
  let C (i : I) := i.1.val.carrier
  let : ∀ i, Category.{v} (C i) := fun i => i.1.val.category
  let : ∀ i, FusionCategory k (C i) := fun i => i.1.val.fusion
  let : ∀ i, BraidedCategory (C i) := fun i => i.2
  obtain ⟨N,hN⟩ := exists_bound_of_finite_quotient _
    (finite_braided_quotient_of_rank_le_over k C (n := n) fun i => i.1.property)
  exact ⟨N,fun D _ _ _ hr => hN fun i => ⟨⟨{ carrier := D i }, hr i⟩, inferInstance⟩⟩

/-- The uniform, fixed-rank formulation of braided rank finiteness. -/
theorem exists_bound (n : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)],
      (∀ i, Nat.card (SimpleClass (C i)) = n) →
      ∃ i j, i ≠ j ∧ Nonempty (LinearBraidedEquivalence k (C i) (C j)) := by
  obtain ⟨N,hN⟩ := exists_bound_of_rank_le.{u,v,z} k n
  exact ⟨N,fun C _ _ _ hr => hN C (fun i => (hr i).le)⟩

end BraidedRankModel
end CatLib
