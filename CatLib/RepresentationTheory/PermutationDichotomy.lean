/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:14:50 +08:00
-/
module

public import CatLib.RepresentationTheory.PermutationInsertion

/-! # A symmetric or alternating vector on many letters

Deligne, *Catégories tensorielles* (2002), Proposition 2.9(c), uses
the classification of irreducible representations of the symmetric
group. We prove the necessary consequence directly, by choosing a
maximal set of symmetric letters and comparing insertion sums.
-/

@[expose] public section
noncomputable section
namespace CatLib.PermutationEigenspace
open Equiv Equiv.Perm Finset
variable {k ι V : Type*} [Field k] [DecidableEq ι]
  [AddCommGroup V] [Module k V] (ρ : Perm ι →* Module.End k V)

/-- The subspace is stable under permutations of the indicated letters. -/
def Stable (W : Submodule k V) (B : Finset ι) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, ∀ v ∈ W, ρ (swap i j) v ∈ W

/-- A nonzero vector in W symmetric (or alternating) on more than n letters. -/
def HasVector (W : Submodule k V) (B : Finset ι) (ε : k) (n : ℕ) : Prop :=
  ∃ A ⊆ B, n < A.card ∧ ∃ v ∈ W, v ≠ 0 ∧ v ∈ eigen ρ ε A

theorem Stable.insertion_mem {B A : Finset ι} {W : Submodule k V} (h : Stable ρ W B)
    (hA : A ⊆ B) {b} (hb : b ∈ B) {v} (hv : v ∈ W) (ε : k) :
    insertion ρ ε A b v ∈ W :=
  W.add_mem hv (W.smul_mem ε (W.sum_mem fun j hj => h b hb j (hA hj) v hv))

theorem Stable.remaining {B : Finset ι} {W : Submodule k V} (h : Stable ρ W B)
    (A : Finset ι) : Stable ρ (W ⊓ eigen ρ 1 A) (B \ A) := by
  intro i hi j hj v hv
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact ⟨h i hi j hj v hv.1, swap_mem ρ hi' hj' hv.2⟩

variable [CharZero k]

/-- If neither set can be enlarged, the two insertion identities
annihilate the vector. The double sums cancel term by term. -/
theorem zero_of_insertions (A Y : Finset ι) (hY : 0 < Y.card) (v : V)
    (p : ∀ y ∈ Y, insertion ρ 1 A y v = 0)
    (q : ∀ x ∈ A, insertion ρ (-1) Y x v = 0) : v = 0 := by
  have hp := Finset.sum_eq_zero p
  have hq := Finset.sum_eq_zero q
  simp only [insertion, one_smul, neg_smul, sum_add_distrib, sum_const,
    sum_neg_distrib] at hp hq
  rw [Finset.sum_comm] at hp
  have e : (Y.card + A.card) • v = 0 := by
    have c : (∑ x ∈ A, ∑ y ∈ Y, ρ (swap y x) v) =
        ∑ x ∈ A, ∑ y ∈ Y, ρ (swap x y) v :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [swap_comm]
    rw [c] at hp
    rw [add_smul, eq_neg_iff_add_eq_zero.mpr hp, eq_neg_iff_add_eq_zero.mpr hq]
    simp
  rw [← Nat.cast_smul_eq_nsmul k] at e
  exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- On more than n*m letters there is either a nonzero vector symmetric
on n+1 of them or a nonzero vector alternating on m+1 of them. -/
theorem dichotomy (n m : ℕ) (B : Finset ι) (W : Submodule k V)
    (hW : Stable ρ W B) (nz : ∃ v ∈ W, v ≠ 0) (size : n*m < B.card) :
    HasVector ρ W B 1 n ∨ HasVector ρ W B (-1) m := by
  classical
  induction m generalizing B W with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨v,hv,ne⟩ := nz
    right
    refine ⟨{i},Finset.singleton_subset_iff.mpr hi,by simp,v,hv,ne,?_⟩
    intro x hx y hy h
    exact (h ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  | succ m ih =>
    by_contra! bad
    let S := B.powerset.filter fun A => ∃ v ∈ W, v ≠ 0 ∧ v ∈ eigen ρ 1 A
    have e : ∅ ∈ S := by
      obtain ⟨v,hv,ne⟩ := nz
      exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), v,hv,ne,
        fun i hi => (notMem_empty i hi).elim⟩
    obtain ⟨A,hA,maximal⟩ := Finset.exists_max_image S Finset.card ⟨_,e⟩
    obtain ⟨hAB,v,hv,ne,ev⟩ := mem_filter.mp hA
    replace hAB := mem_powerset.mp hAB
    have hAn : A.card ≤ n := le_of_not_gt fun h => bad.1 ⟨A,hAB,h,v,hv,ne,ev⟩
    have smaller : n*m < (B \ A).card := by
      rw [card_sdiff_of_subset hAB]
      rw [Nat.mul_succ] at size
      omega
    rcases ih (B \ A) (W ⊓ eigen ρ 1 A) (hW.remaining ρ A)
        ⟨v,⟨hv,ev⟩,ne⟩ smaller with h | h
    · obtain ⟨D,hD,c,w,hw,nw,ew⟩ := h
      exact bad.1 ⟨D,hD.trans sdiff_subset,c,w,hw.1,nw,ew⟩
    obtain ⟨Y,hY,c,w,hw,nw,ew⟩ := h
    have hYB := hY.trans sdiff_subset
    apply nw
    apply zero_of_insertions ρ A Y (by omega)
    · intro y hy
      have out := (mem_sdiff.mp (hY hy)).2
      by_contra h
      have mem : insert y A ∈ S :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (hYB hy) hAB), _,
          hW.insertion_mem ρ hAB (hYB hy) hw.1 1,h,
          insertion_mem ρ (one_mul _) out hw.2⟩
      have lt := maximal (insert y A) mem
      rw [card_insert_of_notMem out] at lt
      omega
    · intro x hx
      have out : x ∉ Y := fun h => (mem_sdiff.mp (hY h)).2 hx
      by_contra h
      exact bad.2 ⟨insert x Y,insert_subset (hAB hx) hYB,
        by rw [card_insert_of_notMem out]; omega, _,
        hW.insertion_mem ρ hYB (hAB hx) hw.1 (-1),h,
        insertion_mem ρ (by simp) out ew⟩

end CatLib.PermutationEigenspace
