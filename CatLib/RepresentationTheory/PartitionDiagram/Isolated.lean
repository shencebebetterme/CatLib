/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:51:40 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Distinct
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # A long cycle on the output row

For a diagram fixed by gluing an arbitrary endomorphism at the input and
a long cycle at the output, pairwise distinct output blocks must all be
singletons if the input row is shorter. Singleton blocks survive gluing
and are permuted transitively by the cycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {A B R : Type}

/-- A singleton output block can be colored separately from all other blocks. -/
def Isolated (P : Setoid (A ⊕ R)) (i : R) : Prop :=
  Respects P (Sum.elim (fun _ => False) (fun j => j = i))

theorem respects_comp {K : Type} (P : Setoid (A ⊕ B)) (Q : Setoid (B ⊕ R))
    (x : A → K) (y : B → K) (z : R → K)
    (h : Respects P (Sum.elim x y)) (j : Respects Q (Sum.elim y z)) :
    Respects (compose P Q) (Sum.elim x z) := by
  obtain ⟨f,hf⟩ := middleEquiv P Q x z ⟨y,h,j⟩
  intro i l e
  rw [← hf i, ← hf l]
  exact congrArg f e

theorem Isolated.precomp {Q : Setoid (B ⊕ R)} {i : R} (h : Isolated Q i)
    (P : Setoid (A ⊕ B)) : Isolated (compose P Q) i := by
  apply respects_comp P Q _ (fun _ => False) _ _ h
  intro a b _
  cases a <;> cases b <;> rfl

theorem Isolated.rotate {P : Setoid (A ⊕ R)} {i : R} (h : Isolated P i)
    (σ : Equiv.Perm R) : Isolated (compose P (graph σ)) (σ i) := by
  apply respects_comp P (graph σ) _ (fun j => j = i) _ h
  rw [respects_graph]
  exact funext fun j => propext σ.injective.eq_iff.symm

theorem exists_isolated [Fintype A] [Fintype R] (P : Setoid (A ⊕ R)) (h : output P = ⊥)
    (short : Fintype.card A < Fintype.card R) : ∃ i, Isolated P i := by
  have sep (i j : R) (r : P.r (.inr i) (.inr j)) : i = j := by
    change (output P).r i j at r
    rw [h] at r
    exact r
  by_contra! bad
  have attached (i : R) : ∃ a, P.r (.inl a) (.inr i) := by
    by_contra! none
    apply bad i
    rintro (a|j) (b|l) r
    · rfl
    · exact propext ⟨False.elim, fun e => none a (e ▸ r)⟩
    · exact propext ⟨fun e => none b (e ▸ P.symm r), False.elim⟩
    · rw [sep j l r]
  choose a ha using attached
  exact short.not_ge (Fintype.card_le_of_injective a (by
    intro i j e
    apply sep
    exact P.trans (P.symm (ha i)) (by rw [e]; exact ha j)))

/-- A permutation consisting of one cycle, including the one-point case. -/
def Transitive (σ : Equiv.Perm R) := ∀ i j, ∃ m : ℕ, σ^[m] i = j

theorem transitive_finRotate (n : ℕ) : Transitive (finRotate (n+1)) := by
  intro i j
  refine ⟨(j-i).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]

theorem fixed_isolated [Fintype A] [Fintype R] (Q : Setoid (A ⊕ A)) (P : Setoid (A ⊕ R))
    (σ : Equiv.Perm R) (cycle : Transitive σ) (short : Fintype.card A < Fintype.card R)
    (sep : output P = ⊥) (fixed : compose (compose Q P) (graph σ) = P) :
    ∀ j, Isolated P j := by
  obtain ⟨i,hi⟩ := exists_isolated P sep short
  intro j
  obtain ⟨m,rfl⟩ := cycle i j
  induction m with
  | zero => exact hi
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simpa only [fixed] using (ih.precomp Q).rotate σ

theorem output_rotate (P : Setoid (A ⊕ R)) (σ : Equiv.Perm R)
    (h : output (compose P (graph σ)) = ⊥) : output P = ⊥ := by
  apply le_antisymm _ bot_le
  intro i j e
  apply σ.injective
  change (⊥ : Setoid R).r (σ i) (σ j)
  rw [← h]
  change boundary P (graph σ) (.inr (σ i)) = boundary P (graph σ) (.inr (σ j))
  exact (Quot.sound (.right (.inr (σ i)) (.inl i) rfl)).trans
    ((Quot.sound (.left (.inr i) (.inr j) e)).trans
      (Quot.sound (.right (.inl j) (.inr (σ j)) rfl)))

end CatLib.PartitionDiagram
