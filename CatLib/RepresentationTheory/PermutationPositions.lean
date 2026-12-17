/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:16:10 +08:00
-/
module

public import CatLib.RepresentationTheory.PermutationDichotomy
public import CatLib.GroupTheory.AdjacentPermutation
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.Interval.Finset.Fin

/-! # Moving symmetric or alternating letters to specified positions

We number tensor factors from the right. By conjugating the permutation
action we can always take the final positions in this numbering, the
ones that were tensored first.
-/

@[expose] public section
noncomputable section
namespace CatLib.PermutationEigenspace
open Equiv Equiv.Perm Finset
variable {k ι V : Type*} [Field k] [DecidableEq ι]
  [AddCommGroup V] [Module k V] (ρ : Perm ι →* Module.End k V)

/-- Transport a simultaneous eigenvector along a permutation. -/
theorem transport {A B : Finset ι} {ε : k} {v : V} (hv : v ∈ eigen ρ ε A)
    (σ : Perm ι) (h : ∀ i ∈ B, σ i ∈ A) : ρ σ⁻¹ v ∈ eigen ρ ε B := by
  intro i hi j hj hij
  rw [← Module.End.mul_apply, ← map_mul, swap_mul_eq_mul_swap, inv_inv, map_mul,
    Module.End.mul_apply, hv _ (h i hi) _ (h j hj) (σ.injective.ne hij), map_smul]

open AdjacentRelations in
/-- A nonzero vector on which adjacent interchanges of the final n+1
letters act with the required sign. -/
theorem positions {N n : ℕ} (π : Perm (Fin N) →* Module.End k V) {ε : k}
    (h : HasVector π ⊤ univ ε n) :
    n+1 ≤ N ∧ ∃ v : V, v ≠ 0 ∧ ∀ i : ℕ, i+1 < N → N ≤ i+(n+1) →
      π (transposition N i) v = ε • v := by
  obtain ⟨A,_,large,v,_,nz,hv⟩ := h
  have hn : n+1 ≤ N := large.trans_le (by simpa using A.card_le_univ)
  let a : Fin N := ⟨N-(n+1),by omega⟩
  obtain ⟨T,hT,c⟩ := Finset.exists_subset_card_eq (show n+1 ≤ A.card from large)
  let e := Finset.equivOfCardEq (s := Ici a) (t := T)
    (by rw [Fin.card_Ici,c]; dsimp [a]; omega)
  let σ := Equiv.extendSubtype e
  have eval : π σ⁻¹ v ∈ eigen π ε (Ici a) :=
    transport π hv σ fun i hi => hT (Equiv.extendSubtype_mem e i hi)
  refine ⟨hn,π σ⁻¹ v,?_,?_⟩
  · intro z
    apply nz
    have f := congrArg (π σ) z
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_zero] at f
  · intro i hi hi'
    rw [transposition,dite_eq_left hi]
    apply eval
    · rw [mem_Ici,Fin.le_def]; dsimp [a]; omega
    · rw [mem_Ici,Fin.le_def]; dsimp [a]; omega
    · exact fun d => Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val d)

end CatLib.PermutationEigenspace
