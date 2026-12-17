/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:01:58 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightSpace
public import Mathlib.GroupTheory.Index

/-! # Averaging over a fully ramified subgroup

The ordinary conjugacy sum projects onto the identity line. A second
average over translates shows that some translate of any nonzero
matrix survives this projection, also for matrices outside the span.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

open scoped BigOperators

variable [Fintype K]

/-- Sum over conjugations by K. -/
def avg (K : Subgroup E) [Fintype K] (v : D) : D :=
  ∑ t : K, M.ρ t.val * v * M.ρ t.val⁻¹

theorem avg_conj (kg : K ≤ G) {t : E} (ht : t ∈ K) (v : D) :
    M.avg K (M.ρ t * v * M.ρ t⁻¹) = M.avg K v := by
  unfold avg
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight (⟨t,ht⟩ : K))
    (fun s : K => M.ρ s.val * v * M.ρ s.val⁻¹)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_inv_rev,
    M.mul (kg s.property) (kg ht), M.mul (G.inv_mem (kg ht)) (G.inv_mem (kg s.property)),
    mul_assoc]

theorem avg_smul (c : k) (v : D) : M.avg K (c • v) = c • M.avg K v := by
  simp only [avg, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

theorem avg_basis (kg : K ≤ G) (full : NoRegularCosets K A χ) {t : E} (ht : t ∈ K) :
    M.avg K (M.ρ t) = (Nat.card K : k) • M.τ (M.ρ t) • (1 : D) := by
  by_cases ha : t ∈ A
  · rw [M.scalar ha, M.avg_smul, map_smul, M.unit, smul_eq_mul, mul_one]
    have h : M.avg K 1 = (Nat.card K : k) • (1 : D) := by
      unfold avg
      simp only [mul_one, fun s : K => M.mul_inv (kg s.property), Finset.sum_const,
        Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rw [h, smul_comm]
  · rw [M.vanish (kg ht) ha, zero_smul, smul_zero]
    have bad : ¬ RegularOver K A χ t := fun r => ha (full t ht r)
    unfold RegularOver at bad
    push Not at bad
    obtain ⟨s, hs, mem, ne⟩ := bad
    have e := M.avg_conj kg hs (M.ρ t)
    rw [← M.conj_eq (kg hs) (kg ht), M.commutator (kg hs) (kg ht) mem, M.avg_smul] at e
    exact (smul_eq_zero.mp (show ((χ ⁅s,t⁆ : k) - 1) • M.avg K (M.ρ t) = 0 by
      rw [sub_smul, one_smul, e, sub_self])).resolve_left
        (fun h => ne (Units.ext (sub_eq_zero.mp h)))

theorem avg_eq (kg : K ≤ G) (full : NoRegularCosets K A χ) {v : D} (hv : v ∈ M.space K) :
    M.avg K v = (Nat.card K : k) • M.τ v • (1 : D) := by
  induction v, hv using M.induction with
  | base _ ht => exact M.avg_basis kg full ht
  | zero => simp [avg]
  | add u v _ _ a b =>
    have h : M.avg K (u+v) = M.avg K u + M.avg K v := by
      simp only [avg, mul_add, add_mul, Finset.sum_add_distrib]
    rw [h, a, b, map_add, add_smul, smul_add]
  | smul c _ _ a => rw [M.avg_smul, a, map_smul, smul_eq_mul, mul_smul, smul_comm c]

theorem avg_commutes (kg : K ≤ G) {t : E} (ht : t ∈ K) (v : D) :
    Commute (M.ρ t) (M.avg K v) := by
  unfold avg
  change M.ρ t * _ = _ * M.ρ t
  rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (⟨t,ht⟩ : K))
    (fun s : K => M.ρ s.val * v * M.ρ s.val⁻¹ * M.ρ t)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_inv_rev,
    M.mul (kg ht) (kg s.property), M.mul (G.inv_mem (kg s.property)) (G.inv_mem (kg ht)),
    mul_assoc, M.inv_mul (kg ht), mul_one]

omit [Fintype K] in
theorem card_ne [Finite E] (kg : K ≤ G) (ord : (Nat.card G : k) ≠ 0) :
    (Nat.card K : k) ≠ 0 := by
  obtain ⟨n, hn⟩ := Subgroup.card_dvd_of_le kg
  rw [hn, Nat.cast_mul] at ord
  exact left_ne_zero_of_mul ord

variable [Finite E]

/-- A sum with constant value on a subgroup and zero off it. -/
theorem sum_on (ak : A ≤ K) (f : K → D) (v : D) (hit : ∀ t : K, t.val ∈ A → f t = v)
    (miss : ∀ t : K, t.val ∉ A → f t = 0) : ∑ t, f t = (Nat.card A : k) • v := by
  classical
  have eq (t : K) : f t = if t.val ∈ A then v else 0 := by
    split
    · exact hit t ‹_›
    · exact miss t ‹_›
  let := Fintype.ofFinite (A.subgroupOf K)
  rw [← Nat.card_congr (subgroupOfEquivOfLe ak).toEquiv]
  simp only [eq, ← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mem_subgroupOf]

/-- A second conjugacy sum isolates the terms with t in A. -/
theorem sum_avg (ak : A ≤ K) (kg : K ≤ G) (full : NoRegularCosets K A χ) (u : D) :
    ∑ b : K, M.avg K (u * M.ρ b.val) * M.ρ b.val⁻¹ =
      (Nat.card A : k) • (Nat.card K : k) • u := by
  unfold avg
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_on ak
  · intro t ht
    have eq (b : K) : M.ρ t.val * (u * M.ρ b.val) * M.ρ t.val⁻¹ * M.ρ b.val⁻¹ = u := by
      have e : M.ρ t.val * (u * M.ρ b.val) = (u * M.ρ b.val) * M.ρ t.val := by
        rw [M.scalar ht, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      rw [e, mul_assoc _ (M.ρ t.val), M.mul_inv (kg t.property), mul_one, mul_assoc,
        M.mul_inv (kg b.property), mul_one]
    simp only [eq, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
  · intro t ht
    have e := M.avg_basis kg full (K.inv_mem t.property)
    rw [M.vanish (kg (K.inv_mem t.property)) (mt A.inv_mem_iff.mp ht),
      zero_smul, smul_zero] at e
    have h := congrArg (fun v => M.ρ t.val * u * v) e
    simpa only [avg, Finset.mul_sum, mul_assoc, mul_zero] using h

theorem exists_avg_ne (ak : A ≤ K) (kg : K ≤ G) (full : NoRegularCosets K A χ)
    (ord : (Nat.card G : k) ≠ 0) {u : D} (ne : u ≠ 0) :
    ∃ b : K, M.avg K (u * M.ρ b.val) ≠ 0 := by
  by_contra! h
  have eq := M.sum_avg ak kg full u
  simp only [h, zero_mul, Finset.sum_const_zero] at eq
  exact (smul_ne_zero (card_ne (ak.trans kg) ord) (smul_ne_zero (card_ne kg ord) ne)) eq.symm

end WeightModel
end CatLib.ProjectiveRep
