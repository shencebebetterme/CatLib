/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:29:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinateDigits

/-! # Frobenius expansions in a finite separable layer -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open IntermediateField

variable [Fintype J] [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra (adjoin k (range z)) L] [IsScalarTower (adjoin k (range z)) L K]
    [Algebra.IsSeparable (adjoin k (range z)) L] {b : MvPolynomial J k}

omit [Fintype J] in
theorem all_pieces (U : Subring K) (co : ∀ j, z j ∈ U) (pow : ∀ x ∈ L, x^p ∈ U) :
    L.toSubring ≤ U := by
  let F := adjoin k (range z)
  have sub : F ≤ L := layer_sub
  have base : F.toSubring ≤ U := by
    intro x hx
    change x ∈ adjoin k (range z) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x m => obtain ⟨j,rfl⟩ := m; exact co j
    | algebraMap c =>
      obtain ⟨a,e⟩ := surjective_frobenius k p c
      rw [← e,frobenius_def,map_pow]
      exact pow _ (L.algebraMap_mem _)
    | add _ _ _ _ u v => exact U.add_mem u v
    | mul _ _ _ _ u v => exact U.mul_mem u v
    | inv x hx h =>
      by_cases n : x = 0
      · rw [n,inv_zero]; exact U.zero_mem
      obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      have t := U.mul_mem (U.pow_mem h r) (pow _ (L.inv_mem (sub hx)))
      rwa [e,pow_succ,← mul_assoc,← mul_pow,mul_inv_cancel₀ n,one_pow,one_mul] at t
  have : CharP F p := F.charP p
  intro x hx
  let y : L := ⟨x,hx⟩
  obtain ⟨P,h⟩ := Affine.Jets.recover (p := p) y (Algebra.IsSeparable.isSeparable F y) 1
  rw [pow_one] at h
  change algebraMap L K y ∈ U
  rw [← h]
  clear h
  induction P using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add,map_add]; exact U.add_mem a b
  | monomial n a =>
    rw [Polynomial.aeval_monomial,map_mul,← IsScalarTower.algebraMap_apply F L K,
      map_pow,map_pow]
    exact U.mul_mem (base a.2) (U.pow_mem (pow _ hx) _)

theorem expansion (x : K) (m : x ∈ L) :
    ∃ a : (J → Fin p) → K, (∀ i, a i ∈ L) ∧ x = ∑ i, digit z i * (a i)^p := by
  have : CharP L p := L.charP p
  let u : J → L := fun j => ⟨z j,layer_sub (F := adjoin k (range z))
    (subset_adjoin _ _ (mem_range_self j))⟩
  let e := algebraMap L K
  have sub := all_pieces (z := z) (L := L) (p := p) ((pieces p u).map e)
    (fun j => ⟨u j,Expanded.coord _,rfl⟩)
    (fun x hx => ⟨(⟨x,hx⟩ : L)^p,Expanded.pow _,map_pow e _ _⟩)
  obtain ⟨w,⟨a,h⟩,rfl⟩ := sub m
  refine ⟨e ∘ a,fun i => (a i).2,?_⟩
  rw [h,map_sum]
  simp only [map_mul,map_pow,digit_map]
  rfl

end Axis

end CatLib.Frobenius.External.Companion.Specialization
