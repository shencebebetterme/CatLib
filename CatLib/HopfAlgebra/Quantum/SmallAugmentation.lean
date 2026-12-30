/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:40:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallCommutator
public import Mathlib.Algebra.Algebra.Operations
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # Left and right ideals of the small quantum group's augmentation ideal -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)
local notation "S" => Specialized D

include odd hl hp in
/-- In the odd-order specialization the ordinary subalgebra and
the divided powers of order ℓ generate the whole algebra. -/
@[elab_as_elim]
theorem period_induction {P : S → Prop} (x : S)
    (base : ∀ y ∈ small D, P y)
    (period : ∀ s i, P (dp D s i l))
    (smul : ∀ (r : k) y, P y → P (r • y))
    (add : ∀ y z, P y → P z → P (y+z))
    (mul : ∀ y z, P y → P z → P (y*z)) : P x := by
  have pow (y : S) (hy : P y) (n : ℕ) : P (y^n) := by
    induction n with
    | zero => rw [pow_zero]; exact base _ (one_mem _)
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hy
  induction x using generator_induction D with
  | one => exact base _ (one_mem _)
  | smul a x hx => exact smul _ _ hx
  | add x y hx hy => exact add _ _ hx hy
  | gen s i n x hx =>
    apply mul _ _ _ hx
    have e := dp_split odd hl (hp i) s (n/l) (Nat.mod_lt n (by omega : 0 < l))
    rw [Nat.mod_add_div' n l] at e
    rw [e]
    exact smul _ _ (mul _ _ (pow _ (base _ (dp_one_mem_small D s i)) _) (pow _ (period s i) _))
  | tor i x hx => exact mul _ _ (base _ (torus_mem_small D i)) hx
  | inv i x hx => exact mul _ _ (base _ (torusInv_mem_small D i)) hx

/-- The augmentation ideal viewed as a vector subspace of the full specialization. -/
def smallPlus : Submodule k S :=
  (small D).toSubmodule ⊓ LinearMap.ker (counit (R := k))

local notation "J" => smallPlus D
local notation "L" => (⊤ : Submodule k S) * J
local notation "RI" => J * (⊤ : Submodule k S)

private theorem left_mem (a : S) {y : S} (hy : y ∈ J) : a*y ∈ L :=
  Submodule.mul_mem_mul Submodule.mem_top hy

private theorem right_mem (a : S) {y : S} (hy : y ∈ J) : y*a ∈ RI :=
  Submodule.mul_mem_mul hy Submodule.mem_top

private theorem normalizes (a : S) (comm : ∀ y ∈ small D, a*y-y*a ∈ small D) :
    (∀ z ∈ L, z*a ∈ L) ∧ (∀ z ∈ RI, a*z ∈ RI) := by
  have c (y : S) (hy : y ∈ J) : a*y-y*a ∈ J := by
    refine ⟨comm _ hy.1, ?_⟩
    change counit (R := k) (a*y-y*a) = 0
    rw [map_sub, Bialgebra.counit_mul, Bialgebra.counit_mul, mul_comm, sub_self]
  constructor
  · intro z hz
    refine Submodule.mul_induction_on (C := fun z => z*a ∈ L) hz ?_ ?_
    · intro b _ y hy
      have w := (L).sub_mem (left_mem D (b*a) hy) (left_mem D b (c y hy))
      simpa only [mul_sub, mul_assoc, sub_sub_cancel] using w
    · intro b d hb hd
      rw [add_mul]
      exact add_mem hb hd
  · intro z hz
    refine Submodule.mul_induction_on (C := fun z => a*z ∈ RI) hz ?_ ?_
    · intro y hy b _
      have w := (RI).add_mem (right_mem D b (c y hy)) (right_mem D (a*b) hy)
      simpa only [sub_mul, mul_assoc, sub_add_cancel] using w
    · intro b d hb hd
      rw [mul_add]
      exact add_mem hb hd

include odd hl hp hedge

private theorem ideals (a : S) : (∀ z ∈ L, z*a ∈ L) ∧ (∀ z ∈ RI, a*z ∈ RI) := by
  induction a using period_induction D odd hl hp with
  | base y hy =>
    exact normalizes D y fun z hz => sub_mem (mul_mem hy hz) (mul_mem hz hy)
  | period s i => exact normalizes D _ fun _ => period_commutator_small D odd hl hp hedge s i
  | smul c a ha =>
    constructor
    · intro z hz; rw [mul_smul_comm]; exact (L).smul_mem _ (ha.1 z hz)
    · intro z hz; rw [smul_mul_assoc]; exact (RI).smul_mem _ (ha.2 z hz)
  | add a b ha hb =>
    constructor
    · intro z hz; rw [mul_add]; exact add_mem (ha.1 z hz) (hb.1 z hz)
    · intro z hz; rw [add_mul]; exact add_mem (ha.2 z hz) (hb.2 z hz)
  | mul a b ha hb =>
    constructor
    · intro z hz; rw [← mul_assoc]; exact hb.1 _ (ha.1 z hz)
    · intro z hz; rw [mul_assoc]; exact ha.2 _ (hb.2 z hz)

theorem smallPlus_commute : (⊤ : Submodule k S) * J = J * (⊤ : Submodule k S) := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr fun a _ y hy => (ideals D odd hl hp hedge a).2 _ ?_
    simpa using right_mem D 1 hy
  · refine Submodule.mul_le.mpr fun y hy a _ => (ideals D odd hl hp hedge a).1 _ ?_
    simpa using left_mem D 1 hy

theorem reduce_one_eq_zero_iff_left (x : S) : reduce D 1 x = 0 ↔ x ∈ L := by
  constructor
  · rw [reduce_eq_zero, periodIdeal_one]
    intro hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem x hx => simpa using left_mem D 1 (show x ∈ J from ⟨hx.1,hx.2⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | neg _ _ a => exact neg_mem a
    | left_absorb a x _ h =>
      rw [smallPlus_commute D odd hl hp hedge] at h ⊢
      exact (ideals D odd hl hp hedge a).2 _ h
    | right_absorb a x _ h => exact (ideals D odd hl hp hedge a).1 _ h
  · intro hx
    refine Submodule.mul_induction_on (C := fun y => reduce D 1 y = 0) hx ?_ ?_
    · intro a _ y hy
      rw [map_mul, reduce_one_small D hy.1, show counit (R := k) y = 0 from hy.2,
        map_zero, mul_zero]
    · intro a b ha hb
      rw [map_add, ha, hb, zero_add]

theorem reduce_one_eq_zero_iff_right (x : S) : reduce D 1 x = 0 ↔ x ∈ RI := by
  rw [reduce_one_eq_zero_iff_left D odd hl hp hedge, smallPlus_commute D odd hl hp hedge]

end CatLib.QuantumGroup.Lusztig
