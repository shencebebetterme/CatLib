/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:17:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CoprimeCentralizer
public import CatLib.FusionCategory.ExactFactorization

/-! # Uniqueness and exact factorization for Hall fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
include nil

/-- A subcategory of order relatively prime to the index of S lies in S.
The ambient subcategory U need not be the entire category. -/
theorem le_of_coprime_index {S T U : Sub} (s : S ≤ U) (t : T ≤ U) {n : ℕ}
    (index : U.natOrder = S.natOrder * n) (cop : T.natOrder.Coprime n) : T ≤ S := by
  have div : T.natOrder ∣ (S ⊓ T).natOrder * n := by
    apply Nat.dvd_of_mul_dvd_mul_left (natOrder_pos nil S)
    rw [order_join nil,mul_left_comm,← index]
    exact mul_comm (S ⊓ T).natOrder U.natOrder ▸
      mul_dvd_mul_right (natOrder_dvd nil (sup_le s t)) (S ⊓ T).natOrder
  have le := Nat.le_of_dvd (natOrder_pos nil _) (cop.dvd_of_dvd_mul_right div)
  exact inf_eq_right.mp (inf_le_right.eq_or_lt.resolve_right fun a =>
    le.not_gt (natOrder_strictMono nil a))

/-- Uniqueness of the Hall factor inside a given fusion subcategory. -/
theorem hall_unique {S T U : Sub} (s : S ≤ U) (t : T ≤ U) {n : ℕ}
    (index : U.natOrder = S.natOrder * n) (cop : S.natOrder.Coprime n)
    (dim : S.natOrder = T.natOrder) : S = T := by
  have a := le_of_coprime_index nil s t index (dim ▸ cop)
  exact (a.eq_or_lt.resolve_right fun lt => (natOrder_strictMono nil lt).ne dim.symm).symm

theorem hall_sup {S T U : Sub} (s : S ≤ U) (t : T ≤ U)
    (cop : S.natOrder.Coprime T.natOrder) (dim : U.natOrder = S.natOrder * T.natOrder) :
    S ⊔ T = U :=
  (sup_le s t).eq_or_lt.resolve_right fun a =>
    (natOrder_strictMono nil a).ne ((order_sup_of_coprime nil S T cop).trans dim.symm)

/-- The object-level factorization comes with mutually centralizing factors.
In particular multiplication is a bijection on simple labels. -/
theorem hall_factorization (S T : Sub) (cop : S.natOrder.Coprime T.natOrder)
    (dim : (⊤ : Sub).natOrder = S.natOrder * T.natOrder) :
    S.ExactFactorization T ∧ S ≤ T.centralizer := by
  refine ⟨(exactFactorization_iff_dim S T).mpr ⟨?_,?_⟩,le_centralizer_of_coprime nil S T cop⟩
  · intro i hi hj
    have h : (S ⊓ T).mem i := ⟨hi,hj⟩
    rw [inf_of_coprime nil S T cop] at h
    exact h
  · rw [← fpDim_top,← natOrder_cast nil,← natOrder_cast nil,← natOrder_cast nil,dim,Nat.cast_mul]

end CatLib.ClosedSimpleClasses
