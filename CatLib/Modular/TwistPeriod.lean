/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:25:03 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Matrix.Mul

/-! # Common period of the twists in a ribbon fusion category

Vafa's theorem makes this period positive. The diagonal matrix of simple
twists has exactly the same order, over every algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "t" => twistScalar k r

/-- Least common multiple of the orders of the simple twists. -/
def ribbonTwistLevelOver : ℕ := Finset.univ.lcm fun i : I => orderOf (t i)
local notation "N" => ribbonTwistLevelOver k r

theorem ribbonTwistLevelOver_pos : 0 < N :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun i _ =>
    (twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i)).orderOf_pos.ne'

instance ribbonTwistLevelOver_neZero : NeZero N := ⟨(ribbonTwistLevelOver_pos k r).ne'⟩

theorem ribbonTwistLevelOver_dvd_iff (n : ℕ) :
    N ∣ n ↔ ∀ i, t i ^ n = 1 := by
  constructor
  · intro h i
    exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_lcm (Finset.mem_univ i)).trans h)
  · intro h
    exact Finset.lcm_dvd fun i _ => orderOf_dvd_iff_pow_eq_one.mpr (h i)

theorem orderOf_twistMatrix_over : orderOf (diagonal t) = N := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, diagonal_pow, ← diagonal_one]
    exact congrArg diagonal (funext ((ribbonTwistLevelOver_dvd_iff k r N).mp dvd_rfl))
  · rw [ribbonTwistLevelOver_dvd_iff]
    have h := pow_orderOf_eq_one (diagonal t)
    rw [diagonal_pow, ← diagonal_one, diagonal_injective.eq_iff] at h
    exact fun i => congrFun h i

end CatLib.FusionCenter
