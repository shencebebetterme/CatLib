/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:26:16 +08:00
-/
module

public import CatLib.FusionRing.Grading.ReturnPeriod
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-! # Shortest positive powers containing a basis element

Split a shortest product at each intermediate step. A repeated label
would let us shorten the product, since positive coefficients cannot cancel.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {I A : Type*} [Fintype I] [Ring A]
namespace PositiveBasis
variable (B : PositiveBasis I A)

theorem factor_coord {x y : A} {l : I} (h : B.basis.repr (x * y) l ≠ 0) :
    ∃ i j, B.basis.repr x i ≠ 0 ∧ B.basis.repr y j ≠ 0 ∧ B.coeff i j l ≠ 0 := by
  change B.basis.coord l (x*y) ≠ 0 at h
  rw [← B.basis.sum_repr x,← B.basis.sum_repr y] at h
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,mul_smul_comm,smul_mul_assoc,map_smul,
    smul_eq_mul] at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact ⟨i,j,left_ne_zero_of_mul (right_ne_zero_of_mul hi),left_ne_zero_of_mul hi,
    right_ne_zero_of_mul (right_ne_zero_of_mul hi)⟩

/-- Any reachable label first occurs within the rank, even if the
degree-zero power is excluded. -/
theorem first_positive_le_card {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i) {l : I} {n : ℕ}
    (h : B.basis.repr (x ^ n) l ≠ 0)
    (min : ∀ m : ℕ, 0 < m → B.basis.repr (x ^ m) l ≠ 0 → n ≤ m) :
    n ≤ Fintype.card I := by
  have split (r : Fin n) : ∃ i, B.basis.repr (x ^ r.val) i ≠ 0 ∧
      ∀ m : ℕ, B.basis.repr (x ^ m) i ≠ 0 → r.val ≤ m := by
    have eq : x ^ r.val * x ^ (n - r.val) = x ^ n := by
      rw [← pow_add,Nat.add_sub_of_le r.isLt.le]
    obtain ⟨i,j,hi,hj,u⟩ := B.factor_coord (l := l) (eq.symm ▸ h :
      B.basis.repr (x ^ r.val * x ^ (n - r.val)) l ≠ 0)
    refine ⟨i,hi,fun m hm => ?_⟩
    have le := min (m + (n - r.val)) (by omega) (B.occurs_pow_add hx hm hj u)
    omega
  choose f hf first using split
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    exact le_antisymm (first i _ (e.symm ▸ hf j)) (first j _ (e ▸ hf i))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

end PositiveBasis
namespace BasedRingData
variable (B : BasedRingData I A) {u : I} (hu : B.basis u = 1)
include hu

theorem short_return {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i) (nz : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card I ∧ B.basis.repr (x ^ n) u ≠ 0 := by
  have pos : ∃ n : ℕ, 0 < n ∧ B.basis.repr (x ^ n) u ≠ 0 := by
    obtain ⟨i,hi⟩ : ∃ i, B.basis.repr x i ≠ 0 := by
      by_contra! he
      exact nz (B.basis.repr.injective (by ext i; rw [he,map_zero]; rfl))
    obtain ⟨n,hn⟩ := B.exists_pos_power_unit_coeff hu i
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    simpa using B.power_support_of_power hx (m := 1) (i := i) (by rwa [pow_one]) (n+1) hn
  obtain ⟨hn,hc⟩ := Nat.find_spec pos
  exact ⟨_,hn,B.first_positive_le_card hx hc (fun m hm h => Nat.find_min' pos ⟨hm,h⟩),hc⟩

theorem powerGenerates_iff_short {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i) (nz : x ≠ 0) :
    B.toPositiveBasis.PowerGenerates x ↔
      ∀ i, ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card I ∧ B.basis.repr (x ^ n) i ≠ 0 := by
  refine ⟨fun h i => ?_,fun h i => ?_⟩
  · obtain ⟨r,hr,_,hru⟩ := B.short_return hu hx nz
    obtain ⟨m,hm⟩ := h i
    have pos : ∃ n : ℕ, 0 < n ∧ B.basis.repr (x ^ n) i ≠ 0 :=
      ⟨r+m,by omega,B.occurs_pow_add hx hru hm (by
        change B.basis.repr (B.basis u * B.basis i) i ≠ 0
        rw [hu,one_mul]; simp)⟩
    obtain ⟨hn,hc⟩ := Nat.find_spec pos
    exact ⟨_,hn,B.first_positive_le_card hx hc (fun _ a b => Nat.find_min' pos ⟨a,b⟩),hc⟩
  obtain ⟨n,_,_,e⟩ := h i
  exact ⟨n,e⟩

theorem powerGenerates_iff_irreducible {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i) (nz : x ≠ 0) :
    B.toPositiveBasis.PowerGenerates x ↔ (Algebra.leftMulMatrix B.basis x).IsIrreducible := by
  have pos (i j) : 0 ≤ Algebra.leftMulMatrix B.basis x i j := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact B.mul_coords_nonneg hx (B.basis_coords_nonneg j) i
  rw [Matrix.isIrreducible_iff_exists_pow_pos pos]
  constructor
  · intro h i j
    obtain ⟨l,hl⟩ := (B.isTransitive_of_unital ⟨u,hu⟩ j i).2
    obtain ⟨n,hn,_,hc⟩ := (B.powerGenerates_iff_short hu hx nz).mp h l
    refine ⟨n,hn,?_⟩
    rw [← map_pow,Algebra.leftMulMatrix_eq_repr_mul]
    have p := B.pow_coords_nonneg hx n
    have q := B.basis_coords_nonneg j
    exact lt_of_le_of_ne (B.mul_coords_nonneg p q i)
      (B.mul_coord_ne_zero p q hc (by simp : B.basis.repr (B.basis j) j ≠ 0) hl).symm
  intro h i
  obtain ⟨n,_,p⟩ := h i u
  rw [← map_pow,Algebra.leftMulMatrix_eq_repr_mul,hu,mul_one] at p
  exact ⟨n,p.ne'⟩

end BasedRingData
end CatLib
