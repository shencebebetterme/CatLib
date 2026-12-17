/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:45:36 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBranching

/-! # First occurrence after adjoining the long first row -/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open YoungDiagram
open scoped Classical
variable (k : Type) [Field k] [CharZero k] {n r : ℕ}

theorem joint_rank_of_depth (p : Nat.Partition n) (q : Nat.Partition r) (h : depth p = r) :
    Module.finrank k (LinearMap.range (joint k p q)) =
      if ofPartition q = ofPartition (tail p) then 1 else 0 := by
  subst r
  have e : ofPartition q = ofPartition (tail p) ↔ q = tail p :=
    ⟨fun a => equivPartition.symm.injective (Subtype.ext a),fun a => congrArg _ a⟩
  rw [joint_rank]
  simp only [e]

theorem joint_pad_rank (q : Nat.Partition r) (h : r + firstRow q ≤ n) (l : Nat.Partition r) :
    Module.finrank k (LinearMap.range (joint k (pad n q h) l)) = if l = q then 1 else 0 := by
  rw [joint_rank_of_depth k _ _ (pad_depth q h),diagram_tail_pad]
  have e : ofPartition l = ofPartition q ↔ l = q :=
    ⟨fun a => equivPartition.symm.injective (Subtype.ext a),fun a => congrArg _ a⟩
  simp only [e]

theorem joint_pad_ne_zero (q : Nat.Partition r) (h : r + firstRow q ≤ n) :
    joint k (pad n q h) q ≠ 0 := by
  intro e
  have hr := joint_pad_rank k q h q
  rw [e,LinearMap.range_zero,finrank_bot,ite_eq_left rfl] at hr
  exact zero_ne_one hr

end CatLib.Specht
