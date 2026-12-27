/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:58:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeTable

/-! # Local dimension ratios in the five rank-three cases

Only near-group tables need an orbit-size bound. For the cubic
table the partial dimension is always an algebraic unit.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open RankThree
variable {S : ClosedSimpleClasses ℂ C} {m : Model}

namespace ThreeTable
variable (t : ThreeTable S m)
include t
local notation "r" => t.atLabel

theorem near_bound (k : ℕ) (hk : k ≤ 2) (eq : table m = selfDualTable 1 0 k 0)
    (x y : I) (ne : x ≠ y) (i : Fin 3) : N (r i).rep x.rep y.rep ≤ 1 := by
  have self : table m i i 0 = 1 := by rw [eq]; fin_cases i <;> rfl
  have off := t.off_diagonal x y ne i self
  have bound := t.diagonal x 2
  simp only [eq,Fin.sum_univ_three] at off bound
  have v : t.count x 2 ≤ 1 := by
    simp [selfDualTable,t.count_zero] at bound
    nlinarith
  fin_cases i <;> simp [selfDualTable,t.count_zero] at off ⊢
  · nlinarith
  · nlinarith [Nat.mul_le_mul_right (t.count x 1) hk,sq_nonneg ((t.count x 1 : ℤ) - 1)]
  nlinarith

include hs in
theorem near_degree (k : ℕ) (eq : table m = selfDualTable 1 0 k 0) :
    degree {i | S.mem i} ≤ 2 := by
  have h := t.character p 1 2
  simp [eq,selfDualTable,Fin.sum_univ_three] at h
  have nz : δ (r 1) ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := (r 1).rep) (p.iso.app _)
  have v : δ (r 2) = 1 := mul_left_cancel₀ nz (h.trans (mul_one _).symm)
  let w : Fin 2 → ℂ := ![1,δ (r 1)]
  rw [← Fintype.card_fin 2]
  apply bound p hs w
  intro a ha
  obtain ⟨i,rfl⟩ := t.covers ha
  apply Submodule.subset_span
  fin_cases i
  · exact ⟨0,(t.unit_value p).symm⟩
  · exact ⟨1,rfl⟩
  exact ⟨0,v.symm⟩

include hs in
theorem pointed_degree (eq : table m = RankThree.pointedTable) : degree {i | S.mem i} ≤ 1 := by
  have dual : r 2 = fusionDualClass ℂ (r 1) := by
    have h := fusionMultiplicity_unit ℂ (r 2) (r 1)
    have u : N (r 2).rep (r 1).rep (fusionUnitClass ℂ).rep = 1 := by
      rw [← t.unit]
      exact (t.mult 2 1 0).trans (by rw [eq]; decide)
    by_contra diff
    rw [u,ite_eq_right diff] at h
    norm_num at h
  have d2 : δ (r 2) = δ (r 1) := by
    rw [dual]
    exact (pivotalDimension_dual_conj p (r 1)).trans (sphericalDimension_real p hs (r 1).rep)
  have sq := t.character p 1 1
  norm_num [eq,RankThree.pointedTable, FusionTable.ofAdd,Fin.sum_univ_three] at sq
  have nz : δ (r 1) ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := (r 1).rep) (p.iso.app _)
  have v : δ (r 1) = 1 := mul_left_cancel₀ nz ((sq.trans d2).trans (mul_one _).symm)
  rw [← Fintype.card_fin 1]
  apply bound p hs (fun _ : Fin 1 => (1 : ℂ))
  intro a ha
  obtain ⟨i,rfl⟩ := t.covers ha
  apply Submodule.subset_span
  refine ⟨0,?_⟩
  fin_cases i
  · exact (t.unit_value p).symm
  · exact v.symm
  exact (d2.trans v).symm

theorem cubic_unit (eq : table m = selfDualTable 1 1 1 0) (x : I) :
    IsIntegral ℤ (OrbitProjector.entry p S x x)⁻¹ := by
  have xx := t.character p 1 1
  have xy := t.character p 1 2
  have yy := t.character p 2 2
  have hu := t.diagonal x 1
  have hv := t.diagonal x 2
  simp [eq,selfDualTable,Fin.sum_univ_three,t.unit_value p,t.count_zero] at xx xy yy hu hv
  rw [OrbitProjector.entry,t.sum_labels]
  change IsIntegral ℤ (∑ i, (t.count x i : ℂ) * δ (r i))⁻¹
  rw [Fin.sum_univ_three,t.count_zero,Nat.cast_one,one_mul,t.unit_value p,
    mul_comm (t.count x 1 : ℂ),mul_comm (t.count x 2 : ℂ)]
  exact Perron.cubicInverse _ _ (pivotalDimension_isIntegral ℂ p _) (pivotalDimension_isIntegral ℂ p _)
    _ _ hu hv xx xy yy

end ThreeTable
include hs in
theorem three_ratio (S : ClosedSimpleClasses ℂ C) (rank : (univ.filter S.mem).card = 3)
    (minimal : (univ.filter (· ∈ orbit (B) S.mem x)).card = degree {a | S.mem a})
    (hy : y ∈ orbit (B) S.mem x) :
    IsIntegral ℤ (d y / d x) := by
  obtain ⟨m,⟨t⟩⟩ := ThreeTable.exists_table S rank
  have near (k : ℕ) (hk : k ≤ 2) (eq : table m = selfDualTable 1 0 k 0) :
      IsIntegral ℤ (d y / d x) := by
    obtain ⟨a,ha,occ⟩ := hy
    obtain ⟨i,rfl⟩ := t.covers ha
    exact ratio_of_two S (minimal.trans_le (t.near_degree p hs k eq)) ha occ
      (fun e => t.near_bound k hk eq x y e i)
  cases m with
  | ising => exact near 0 (by decide) rfl
  | repS3 => exact near 1 (by decide) rfl
  | evenE6 => exact near 2 (by decide) rfl
  | evenSU2Five => exact ratio_of_unit p hs S hy (t.cubic_unit p rfl x)
  | pointed =>
    have small := minimal.trans_le (t.pointed_degree p hs rfl)
    have ne := card_le_one.mp small y (mem_filter.mpr ⟨mem_univ _,hy⟩) x
      (mem_filter.mpr ⟨mem_univ _,self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels S) x⟩)
    rw [ne,div_self ((signed_weights C).nonzero x)]
    exact isIntegral_one

include hs in
theorem three_safe (S : ClosedSimpleClasses ℂ C) (rank : (univ.filter S.mem).card = 3)
    (sub : {a | S.mem a} ⊆ T n)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (ha : S.mem a) : Safe (piece C n x) a := by
  intro i hi j occ
  have mem : j ∈ orbit (B) S.mem i := ⟨a,ha,occ⟩
  have hj := trans (B) (closed_stage (B) n) hi ⟨a,sub ha,occ⟩
  exact ⟨three_ratio p hs S rank (suborbit_eq p hs S sub full hi) mem,
    three_ratio p hs S rank (suborbit_eq p hs S sub full hj) (back (B) (closed_labels S) mem)⟩

end OrbitDegree
end CatLib.Frobenius.Tower
