/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:45:50 +08:00
-/
module

public import CatLib.Classification.Modular.WittReduction
public import CatLib.Classification.Modular.Pointed.WittInverse
public import CatLib.Classification.RankFive.Modular.AdjointTensor
public import CatLib.FusionCategory.Fermionic.IsingGenerator
public import CatLib.FusionCategory.Fibonacci.PointedComparison
public import CatLib.Models.SlTwo.EvenChoices

/-! # Reversal of a minimal modular representative

A completely anisotropic low-rank modular category which is braided
equivalent to its reverse must be pointed. For a Fibonacci square the
only possible permutation of generators would make their twists inverse,
which is precisely the case admitting the diagonal algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory FusionCenter LowRankPointed
open ModularData PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}

namespace RibbonStructure.IsModular

theorem reverse (m : r.IsModular ℂ) :
    let s := r.reverse
    letI := reverseBraiding C
    s.IsModular ℂ := by
  have u := nondegenerate_reverse (r.isMugerNondegenerate_of_isModular ℂ m)
  let s := r.reverse
  let := reverseBraiding C
  let := BraidedFusionCategory.ofExisting ℂ C
  exact s.isModular_iff_isMugerNondegenerate.mpr u

theorem reverse_wittClass (m : r.IsModular ℂ) :
    let mr := m.reverse
    let w := m.wittClass
    letI := reverseBraiding C
    mr.wittClass = -w :=
  m.nondegenerateModel.wittClass_reverse

private theorem table {n : ℕ} {t : FusionTable n} {u d} (p : t.Laws u d)
    (h : FusionTable.Relabels (categoryRule ℂ C) t) :
    ∃ e : Fin n ≃ SimpleClass C, categoryTable ℂ e = t := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨q⟩ := (categorification_iff_relabels ℂ p).mpr h
  let X : FusionTable.Realization ℂ p := { C := C, identification := q }
  exact ⟨q.indices,X.categoryTable_indices⟩

local notation "Reversible" => @IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ _ (reverseBraiding C)

private theorem even {d : ℕ} (pos : 0 < d)
    (h : FusionTable.Relabels (categoryRule ℂ C) (psu2Rule d)) :
    ¬ Reversible := by
  obtain ⟨e,w⟩ := table (SlTwo.evenTable_laws (2 * d + 1))
    (h.trans (FusionTable.relabels_reindex _ (evenLabels d)))
  exact SlTwo.even_not_braided_reverse (ℓ := 2 * d + 1) (by omega) (by omega) e w

private theorem square [Fintype (SimpleClass C)] (P : Fibonacci.SquareFactors C)
    (s : RibbonStructure C) (a : IsCompletelyAnisotropic ℂ C) :
    ¬ Reversible := by
  intro v
  have w := @Fibonacci.SquareFactors.twists_eq C C _ _ _ _ _ _ P P _ (reverseBraiding C)
    s s.reverse v
  simp only [Fibonacci.SquareFactors.twists,Sym2.eq_iff,Subtype.mk.injEq,
    reverseRibbon_twist_over] at w
  rcases w with ⟨p,_⟩ | ⟨p,_⟩
  · exact Complex.primitive_ne_inv (by decide) (P.primitive s 1 (.inl rfl)) p
  apply (P.completelyAnisotropic_iff s).mp a
  rw [P.third_twist,p,inv_mul_cancel₀ ((P.primitive s 2 (.inr rfl)).ne_zero (by decide))]

private theorem ising (m : r.IsModular ℂ) (d : fusionGlobalFPDim (C := C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) :
    m.wittClass ≠ -m.wittClass := by
  obtain ⟨_,X,⟨E⟩,gen⟩ := Witt.exists_ising_generator d np
  have g := Witt.card_isingSubgroup ℂ
  rw [gen,Nat.card_zmultiples] at g
  rw [ne_eq,wittClass,m.nondegenerateModel.wittClass_eq (M := X) E.symm,
    ← add_eq_zero_iff_eq_neg,← two_smul ℕ,← addOrderOf_dvd_iff_nsmul_eq_zero,g]
  decide

/-- No nonpointed anisotropic row of ranks two through five is invariant
under reversal, even after passing to the Witt group. -/
theorem pointed_of_self_inverse (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
    (a : IsCompletelyAnisotropic ℂ C) (eq : m.wittClass = -m.wittClass) :
    IsPointedTensorCategory (C := C) := by
  by_contra np
  have v : Reversible :=
    (@isBraidedEquivalent_iff_nonempty ℂ _ C C _ _ _ _ _ (reverseBraiding C) _ _ _ _).mpr
      ((m.nondegenerateModel.wittClass_eq_neg_iff_braided m.nondegenerateModel a a).mp eq)
  let := SimpleClass.fintype ℂ C
  obtain ⟨i,h⟩ := LowRankModular.cover lo hi m rfl
  generalize hn : Nat.card (SimpleClass C) = n at lo hi i h
  interval_cases n <;> fin_cases i
  · exact np (Shape.cyclicTwo.groupOfSimples h).choose_spec.isPointed
  · exact Fibonacci.not_braided_reverse hn np v
  · exact np (Shape.cyclicThree.groupOfSimples h).choose_spec.isPointed
  · obtain ⟨d,p⟩ := Ising.marking_iff.mp
      ((categorification_iff_relabels ℂ (RankThree.table_laws .ising)).mpr h)
    exact m.ising d p eq
  · exact even (d := 2) (by decide) (h.trans adjointFive_labels) v
  · exact np (Shape.cyclicFour.groupOfSimples h).choose_spec.isPointed
  · exact np (Shape.kleinFour.groupOfSimples h).choose_spec.isPointed
  · exact even (d := 3) (by decide) (h.trans adjointSeven_labels) v
  · obtain ⟨e,w⟩ := table (RankFour.Model.table_laws .fibonacciTimesC2) h
    exact Fibonacci.PointedFactors.not_braided_reverse ⟨e,w⟩ v
  · obtain ⟨e,w⟩ := table (RankFour.Model.table_laws .fibonacciSquared) h
    exact square ⟨e,w⟩ r a v
  · exact np (Shape.cyclicFive.groupOfSimples h).choose_spec.isPointed
  · obtain ⟨e,w⟩ := table (SlTwo.table_laws 4) (h.trans suTwoFour_labels)
    exact (by decide : (1:ℕ) ≠ 2)
      ((completelyAnisotropic_iff_card.mp a).symm.trans (SlTwo.LevelFour.card_etale e w))
  · exact even (d := 4) (by decide) (h.trans adjointNine_labels) v
  · obtain ⟨e,w⟩ := table (RankFive.table_laws .adjointSU3Level4) h
    exact Complex.primitive_ne_inv (by decide) (AdjointThreeFour.primitive w r)
      ((AdjointThreeFour.reversed_iff w w r r).mp v)

/-- The nonzero, self-inverse minimal categories are exactly the three
specified metric groups. The conclusion is a braided equivalence. -/
theorem self_inverse_iff (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
    (a : IsCompletelyAnisotropic ℂ C) :
    m.wittClass = -m.wittClass ↔
      ∃ x : LowRankPointed.Involution, Nonempty (LinearBraidedEquivalence ℂ x.val.Model C) := by
  constructor
  · intro eq
    let := PointedFusionCategory.ofExisting ℂ C (m.pointed_of_self_inverse lo hi a eq)
    obtain ⟨b,⟨E⟩,_⟩ := braided_classification
      (r.isMugerNondegenerate_of_isModular ℂ m) lo hi
    have w : m.wittClass = b.witt.val := m.nondegenerateModel.wittClass_eq (M := b.wittModel) E
    rw [w] at eq
    exact ⟨⟨b,(b.self_inverse_iff.mp eq).resolve_left (not_not.mpr ((b.anisotropic_iff E).mp a))⟩,
      ⟨E⟩⟩
  · rintro ⟨x,⟨E⟩⟩
    have w : m.wittClass = x.value := m.nondegenerateModel.wittClass_eq (M := x.val.wittModel) E
    rw [w]
    exact x.self_inverse

end RibbonStructure.IsModular
end CatLib
