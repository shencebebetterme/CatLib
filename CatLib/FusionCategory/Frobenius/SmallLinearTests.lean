/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:00:46 +08:00
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A finite test for simultaneous linear equations

At most d equations suffice to cut the common homogeneous kernel out
of a d-dimensional space. A solution of those chosen equations solves
all the others provided each single extension remains consistent.
-/

@[expose] public section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical

variable {K V ι W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (A : ι → V →ₗ[K] W)

private def common (s : Finset ι) : Submodule K V where
  carrier := {x | ∀ i ∈ s, A i x = 0}
  zero_mem' := fun i _ => map_zero _
  add_mem' := fun {x y} hx hy i hi => by rw [map_add,hx i hi,hy i hi,add_zero]
  smul_mem' := fun r x hx i hi => by rw [map_smul,hx i hi,smul_zero]

private theorem cut_kernel (s : Finset ι) :
    ∃ t : Finset ι, t.card ≤ s.card + finrank K (common A s) ∧
      ∀ x ∈ common A t, ∀ i, A i x = 0 := by
  induction d : finrank K (common A s) using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases all : ∀ x ∈ common A s, ∀ i, A i x = 0
    · exact ⟨s,by omega,all⟩
    push Not at all
    obtain ⟨x,hx,i,ne⟩ := all
    have lt : common A (insert i s) < common A s := by
      refine lt_of_le_not_ge (fun v hv j hj => hv j (Finset.mem_insert_of_mem hj)) ?_
      exact fun le => ne (le hx i (Finset.mem_insert_self _ _))
    have lt' := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨t,card,h⟩ := ih _ (lt'.trans_eq d) _ rfl
    have := Finset.card_insert_le i s
    exact ⟨t,by omega,h⟩

theorem solve_of_small_tests (b : ι → W)
    (localSol : ∀ s : Finset ι, s.card ≤ finrank K V + 1 → ∃ x, ∀ i ∈ s, A i x = b i) :
    ∃ x, ∀ i, A i x = b i := by
  obtain ⟨t,card,kill⟩ := cut_kernel A ∅
  have le := (common A ∅).finrank_le
  rw [Finset.card_empty] at card
  obtain ⟨x,hx⟩ := localSol t (by omega)
  refine ⟨x,fun i => ?_⟩
  have := Finset.card_insert_le i t
  obtain ⟨y,hy⟩ := localSol (insert i t) (by omega)
  have mem : x-y ∈ common A t := by
    intro j hj
    rw [map_sub,hx j hj,hy j (Finset.mem_insert_of_mem hj),sub_self]
  have eq := kill _ mem i
  rwa [map_sub,hy i (Finset.mem_insert_self _ _),sub_eq_zero] at eq

end CatLib.Frobenius.Boundary
