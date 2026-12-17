/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:24:56 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Through

/-! # Permutation diagrams in a composite

If gluing two diagrams gives a permutation, every input block must
propagate, and different inputs must be in different blocks. Thus the
middle row is at least as long as the outside rows. In a single partition
algebra both factors must themselves be permutations.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {A B : Type} (P : Setoid (A ⊕ B)) (Q : Setoid (B ⊕ A))
    {σ : Equiv.Perm A} (e : compose P Q = graph σ)
include e

theorem input_injective : Function.Injective (inputBlock P) := by
  intro i j h
  have r : (compose P Q).r (.inl i) (.inl j) :=
    Quot.sound (.left _ _ (Quotient.exact h))
  rw [e] at r
  exact σ.injective r

theorem input_propagates (i : A) : inputBlock P i ∈ Set.range (outputBlock P) := by
  by_contra bad
  let x (a : A) := inputBlock P a = inputBlock P i
  have z : Respects P (Sum.elim x (fun _ => False)) := by
    have eq : Sum.elim x (fun _ : B => False) =
        (fun q => q = inputBlock P i) ∘ Quotient.mk P := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact propext ⟨False.elim, fun h => bad ⟨j,h⟩⟩
    rw [eq]
    exact fun _ _ r => congrArg (fun q => q = inputBlock P i) (Quotient.sound r)
  have outside := respects_comp P Q x (fun _ => False) (fun _ => False) z
    (by intro a b _; cases a <;> cases b <;> rfl)
  rw [e] at outside
  exact (show x i = False from outside (.inl i) (.inr (σ i)) rfl).mp rfl

theorem through_of_permutation [Fintype A] [Fintype B] :
    Fintype.card A ≤ Fintype.card (Through P) := by
  let f (i : A) : Through P := ⟨inputBlock P i, ⟨i,rfl⟩,input_propagates P Q e i⟩
  exact Fintype.card_le_of_injective f fun _ _ h => input_injective P Q e (congrArg Subtype.val h)

theorem length_of_permutation [Fintype A] [Fintype B] : Fintype.card A ≤ Fintype.card B := by
  choose f hf using input_propagates P Q e
  apply Fintype.card_le_of_injective f
  intro i j h
  apply input_injective P Q e
  rw [← hf, ← hf, h]

omit e in
theorem permutation_factors [Fintype A] {P Q : Setoid (A ⊕ A)} (h : compose P Q = graph σ) :
    (∃ s : Equiv.Perm A, P = graph s) ∧ (∃ t : Equiv.Perm A, Q = graph t) := by
  obtain ⟨s,rfl⟩ := graph_of_full_rank P (through_of_permutation P Q h)
  refine ⟨⟨s,rfl⟩,s.symm.trans σ,?_⟩
  have r := (assoc (graph s.symm) (graph s) Q).2
  rwa [(graph_comp _ _).2, Equiv.symm_trans_self, (id_comp _).2, h, (graph_comp _ _).2] at r

end CatLib.PartitionDiagram
