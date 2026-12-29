/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:47 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Channels
public import CatLib.Models.TambaraYamagami.IsingParameter
import Mathlib.Tactic.IntervalCases

/-! # Recoupling from the truncated quantum tensor product

Compose the two inclusions down the left path with the two projections
up the right path. Read the resulting scalar on the highest vector of
the output module. All maps use the same ordered weight bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Weight TambaraYamagami
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

def label : Weight → Label (ZMod 2)
  | vacuum => .grp 0
  | spin => .duality
  | vector => .grp 1

def weight : Label (ZMod 2) → Weight
  | .grp a => if a = 0 then vacuum else vector
  | .duality => spin

@[simp] theorem weight_label (a : Weight) : weight (label a) = a := by cases a <;> decide

@[simp] theorem label_weight (a : Label (ZMod 2)) : label (weight a) = a := by
  cases a with
  | duality => rfl
  | grp x =>
    have e : x = 0 ∨ x = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
    rcases e with rfl | rfl <;> decide

theorem channel_iff (a b c : Weight) :
    channel a b c ↔ fusion (label a) (label b) (label c) ≠ 0 := by
  cases a <;> cases b <;> cases c <;> decide

variable {k : Type} [Field k] (q : k)

/-- The (0,0)-entry of the composite of the two changes of basis. -/
def overlap (a b c d u v : Weight) : k :=
  ∑ r : BasisIndex u, ∑ l : BasisIndex c,
    inc q u c d (r,l) 0 *
    ∑ i : BasisIndex a, ∑ j : BasisIndex b,
      inc q a b u (i,j) r *
      ∑ s : BasisIndex v, proj q b c v s (j,l) * proj q a v d 0 (i,s)

/-- The recoupling matrix is extended by zero away from allowed paths. -/
def coefficient (a b c d u v : Weight) : k :=
  if channel a b u ∧ channel u c d ∧ channel b c v ∧ channel a v d then
    overlap q a b c d u v
  else 0

variable {q} [CharZero k] (hq : IsPrimitiveRoot q 8)

include hq in
theorem neg_primitive : IsPrimitiveRoot (-q) 8 := by
  have h : (-q)^4 = -1 := by rw [show (-q)^4 = q^4 by ring, fourth hq]
  rw [IsPrimitiveRoot.iff_orderOf]
  have e : (-q)^8 = 1 := by rw [show 8 = 4 * 2 by rfl,pow_mul,h,neg_sq,one_pow]
  have hd := orderOf_dvd_of_pow_eq_one e
  have alt : ∀ n : ℕ, n ∣ 8 → n ∣ 4 ∨ n = 8 := by
    intro n hn
    have le := Nat.le_of_dvd (by decide) hn
    interval_cases n <;> norm_num at *
  refine (alt _ hd).resolve_left fun d => ?_
  have eq := (orderOf_dvd_iff_pow_eq_one.mp d).symm.trans h
  norm_num at eq

/-- The minus sign comes from the invariant alternating quantum form on
the two-dimensional module. -/
theorem overlap_eq (a b c d u v : Weight)
    (h₁ : channel a b u) (h₂ : channel u c d)
    (h₃ : channel b c v) (h₄ : channel a v d) :
    overlap q a b c d u v =
      fSymbol (isingPairing k) (isingTau (-q) (neg_primitive hq))
        (label a) (label b) (label c) (label d) (label u) (label v) := by
  have hf := fourth hq
  cases a <;> cases b <;> cases u <;> simp [channel] at h₁ <;>
    cases c <;> cases d <;> simp [channel] at h₂ <;>
    cases v <;> simp [channel] at h₃ h₄ <;>
    simp [overlap, BasisIndex, highest, Fin.sum_univ_succ, inc, proj, incEntry, projEntry,
      label, fSymbol, fusion, isingPairing, isingTau, inverse hq,
      show (1 + 1 : ZMod 2) = 0 by decide] <;> grind

end CatLib.VerlindeTwo
