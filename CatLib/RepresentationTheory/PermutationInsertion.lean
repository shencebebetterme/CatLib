/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:13:48 +08:00
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-! # Symmetric and alternating insertion in a permutation representation

Given a vector on which transpositions in a set of letters act by ε,
the signed sum over coset representatives adds one further letter.
For ε = 1 this is symmetric insertion, for ε = -1 alternating insertion.
-/

@[expose] public section
noncomputable section
namespace CatLib.PermutationEigenspace
open Equiv Equiv.Perm Finset
variable {k ι V : Type*} [Field k] [DecidableEq ι]
  [AddCommGroup V] [Module k V] (ρ : Perm ι →* Module.End k V)

/-- Simultaneous transposition eigenvectors on a subset. -/
def eigen (ε : k) (S : Finset ι) : Submodule k V where
  carrier := {v | ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ (swap i j) v = ε • v}
  zero_mem' := by intros i _ j _ _; rw [map_zero, smul_zero]
  add_mem' {v w} hv hw := by
    intro i hi j hj h
    rw [map_add, hv i hi j hj h, hw i hi j hj h, smul_add]
  smul_mem' c v hv := by
    intro i hi j hj h
    rw [map_smul, hv i hi j hj h, smul_comm]

/-- Unnormalized insertion, with the identity term separated out. -/
def insertion (ε : k) (S : Finset ι) (a : ι) (v : V) : V :=
  v + ε • ∑ j ∈ S, ρ (swap a j) v

variable {ε : k} {S : Finset ι} {a : ι} {v : V}

theorem insertion_swap (e : ε * ε = 1) (ha : a ∉ S) (hv : v ∈ eigen ρ ε S)
    {i : ι} (hi : i ∈ S) :
    ρ (swap a i) (insertion ρ ε S a v) = ε • insertion ρ ε S a v := by
  have h (j : ι) (hj : j ∈ S.erase i) :
      ρ (swap a i) (ρ (swap a j) v) = ε • ρ (swap a j) v := by
    obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
    have hia : i ≠ a := fun d => ha (d ▸ hi)
    rw [← Module.End.mul_apply, ← map_mul, swap_mul_eq_mul_swap, swap_inv,
      swap_apply_left, swap_apply_of_ne_of_ne hia hji.symm,
      map_mul, Module.End.mul_apply, hv j hj i hi hji, map_smul]
  have sq : ρ (swap a i) (ρ (swap a i) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, swap_mul_self, map_one, Module.End.one_apply]
  have rest : ρ (swap a i) (∑ j ∈ S.erase i, ρ (swap a j) v) =
      ε • ∑ j ∈ S.erase i, ρ (swap a j) v := by
    rw [map_sum, Finset.smul_sum]
    exact sum_congr rfl h
  unfold insertion
  rw [← add_sum_erase _ _ hi, map_add, map_smul, map_add, sq, rest,
    smul_add, smul_smul, e, one_smul, smul_add, smul_smul, e, one_smul]
  ac_rfl

theorem insertion_mem (e : ε * ε = 1) (ha : a ∉ S) (hv : v ∈ eigen ρ ε S) :
    insertion ρ ε S a v ∈ eigen ρ ε (insert a S) := by
  intro i hi' j hj' hij
  rcases Finset.mem_insert.mp hi' with rfl | hi
  · exact insertion_swap ρ e ha hv ((Finset.mem_insert.mp hj').resolve_left hij.symm)
  rcases Finset.mem_insert.mp hj' with rfl | hj
  · rw [swap_comm]
    exact insertion_swap ρ e ha hv hi
  have hia : i ≠ a := fun d => ha (d ▸ hi)
  rw [swap_comm i j, ← swap_mul_swap_mul_swap hia hij, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply, insertion_swap ρ e ha hv hj, map_smul,
    swap_comm i a, insertion_swap ρ e ha hv hi, smul_smul, e, one_smul,
    insertion_swap ρ e ha hv hj]

/-- A transposition off the chosen letters preserves their common
eigenspace. -/
theorem swap_mem {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (hv : v ∈ eigen ρ ε S) :
    ρ (swap i j) v ∈ eigen ρ ε S := by
  intro a ha b hb h
  rw [← Module.End.mul_apply, ← map_mul, swap_mul_eq_mul_swap, swap_inv,
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hi) (ne_of_mem_of_not_mem ha hj),
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hb hi) (ne_of_mem_of_not_mem hb hj),
    map_mul, Module.End.mul_apply, hv a ha b hb h, map_smul]

end CatLib.PermutationEigenspace
