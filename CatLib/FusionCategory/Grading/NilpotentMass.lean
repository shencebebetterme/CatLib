/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:15:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.WeakIntegrality
public import CatLib.FusionCategory.Dimension.CentralizerFormula
public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionRing.Grading.PrimePower

/-! # Integer orders of subcategories in a nilpotent fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)

theorem relativeIndex_integral {S T : Sub} (h : S ≤ T) :
    IsIntegral ℤ (T.fpDim / S.fpDim) := by
  let := S.fusionCategory
  let := T.fusionCategory
  let i := ObjectProperty.ιOfLE ((S.property_le_iff T).mpr h)
  let : i.Additive := ⟨by intros; rfl⟩
  let : i.Linear k := ⟨by intros; rfl⟩
  exact categoricalLagrange k i (Functor.FullyFaithful.ofFullyFaithful i)

/-- The natural number order, used when the ambient category is nilpotent. -/
def natOrder (S : Sub) := ⌊S.fpDim⌋₊

include nil

omit [CharZero k] in
theorem natOrder_cast (S : Sub) : (S.natOrder : ℝ) = S.fpDim := by
  obtain ⟨n,h⟩ := S.exists_nat_fpDim_of_nilpotent nil
  rw [natOrder,h,Nat.floor_natCast]

omit [CharZero k] in
theorem natOrder_pos (S : Sub) : 0 < S.natOrder := by
  have h := S.fpDim_pos
  rw [← natOrder_cast nil] at h
  exact_mod_cast h

omit [CharZero k] in
theorem natOrder_strictMono : StrictMono (natOrder (k := k) (C := C)) := by
  intro S T h
  have a := strictMono_fpDim h
  rw [← natOrder_cast nil,← natOrder_cast nil] at a
  exact_mod_cast a

theorem natOrder_dvd {S T : Sub} (h : S ≤ T) : S.natOrder ∣ T.natOrder := by
  apply dvd_of_integral_natCast_div (K := ℝ) (natOrder_pos nil S).ne'
  rw [natOrder_cast nil,natOrder_cast nil]
  exact relativeIndex_integral h

omit nil [CharZero k] in
theorem natOrder_trivial : (trivial (C := C) k).natOrder = 1 := by
  rw [natOrder,fpDim_trivial,Nat.floor_one]

omit [CharZero k] in
theorem natOrder_one (S : Sub) : S.natOrder = 1 ↔ S = trivial k := by
  rw [← natOrder_trivial (C := C) (k := k)]
  exact ⟨fun h => (S.trivial_le.eq_or_lt.resolve_right fun a =>
    (natOrder_strictMono nil a).ne h.symm).symm,congrArg natOrder⟩

end CatLib.ClosedSimpleClasses
