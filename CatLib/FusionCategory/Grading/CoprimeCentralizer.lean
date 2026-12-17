/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:16:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentMass

/-! # Coprime fusion subcategories centralize each other -/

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

omit [CharZero k] in
theorem order_join (S T : Sub) :
    S.natOrder * T.natOrder = (S ⊔ T).natOrder * (S ⊓ T).natOrder := by
  have e := S.fpDim_mul_eq_sup_mul_inf T
  simp only [← natOrder_cast nil] at e
  exact_mod_cast e

theorem order_centralizer (S : Sub) :
    S.natOrder * S.centralizer.natOrder =
      (⊤ : Sub).natOrder * (S ⊓ (⊤ : Sub).centralizer).natOrder := by
  have e := S.fpDim_mul_centralizer
  rw [← fpDim_top] at e
  simp only [← natOrder_cast nil] at e
  exact_mod_cast e

/-- The index in S of the objects centralizing T divides the order of T. -/
theorem dvd_mul_centralizer_inf (S T : Sub) :
    S.natOrder ∣ (S ⊓ T.centralizer).natOrder * T.natOrder := by
  let U := S ⊔ T.centralizer
  apply Nat.dvd_of_mul_dvd_mul_left (natOrder_pos nil U)
  rw [← mul_assoc,show U = S ⊔ T.centralizer from rfl,← order_join nil,mul_assoc,mul_comm T.centralizer.natOrder,
    order_centralizer nil]
  obtain ⟨a,h⟩ := natOrder_dvd nil (le_top : U ≤ ⊤)
  rw [h]
  exact ⟨a * (T ⊓ (⊤ : Sub).centralizer).natOrder,by ring⟩

theorem le_centralizer_of_coprime (S T : Sub) (h : S.natOrder.Coprime T.natOrder) :
    S ≤ T.centralizer := by
  have d := h.dvd_of_dvd_mul_right (dvd_mul_centralizer_inf nil S T)
  have le := Nat.le_of_dvd (natOrder_pos nil _) d
  exact (inf_eq_left.mp (inf_le_left.eq_or_lt.resolve_right fun a =>
    le.not_gt (natOrder_strictMono nil a)))

theorem inf_of_coprime (S T : Sub) (h : S.natOrder.Coprime T.natOrder) :
    S ⊓ T = trivial k := by
  apply (natOrder_one nil _).mp
  exact Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd
    (natOrder_dvd nil (inf_le_left : S ⊓ T ≤ S)) (natOrder_dvd nil inf_le_right))

theorem order_sup_of_coprime (S T : Sub) (h : S.natOrder.Coprime T.natOrder) :
    (S ⊔ T).natOrder = S.natOrder * T.natOrder := by
  rw [order_join nil,inf_of_coprime nil S T h,natOrder_trivial,mul_one]

end CatLib.ClosedSimpleClasses
