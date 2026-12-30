/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:07:25 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TensorEntries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Solving the residual pentagon constraints on the S₄ rule -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open FSymbol FSymbol.Five Reconstruction LaurentTable

namespace Partial

set_option maxRecDepth 10000

variable {P : Data} (p : Fixed P)

include p in
private theorem initial : ∀ i ∈ seeds, P.val i = scalar (P.val 314243) (P.val 333333) i := by
  refine List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,?_⟩⟩⟩⟩⟩
  · rw [scalar, show formula 0 = [] by decide +kernel]
    simp [eval]
  · rw [scalar, show formula 1 = [(12,0,0)] by decide +kernel]
    norm_num [eval,LaurentTable.weight]
  · rw [p.half, scalar, show formula 222200 = [(6,0,0)] by decide +kernel]
    norm_num [eval,LaurentTable.weight]
  · rw [scalar, show formula 314243 = [(12,1,0)] by decide +kernel]
    norm_num [eval,LaurentTable.weight]
  · rw [scalar, show formula 333333 = [(12,0,1)] by decide +kernel]
    norm_num [eval,LaurentTable.weight]
  · intro i m
    obtain ⟨q,t,rfl⟩ := List.mem_map.mp m
    rw [p q t, scalar, (by decide +kernel : ∀ u ∈ pivots,
      formula u.1 = [(12,0,0)]) q t]
    norm_num [eval,LaurentTable.weight]

include p in
theorem computed : ∀ i ∈ known, P.val i = scalar (P.val 314243) (P.val 333333) i := by
  have hb : P.val 314243 ≠ 0 := P.single (by decide +kernel)
  have hc := diagonal_ne P
  refine matched_on plan valid_plan _ ?_ ?_ ?_ ?_ (initial p)
  · rw [scalar, show formula 0 = [] by decide +kernel]
    simp [eval]
  · intro u m _
    rw [target_check u m]
  · intro u m
    simpa only [scalar, Nat.cast_ofNat] using holds (equation_check u m) hb (P.val 333333)
  · intro i m
    exact div_ne_zero (eval_ne (unit_check i m) hb hc) (by norm_num)

include p in
theorem value {i : ℕ} {A : LaurentTable.Polynomial}
    (m : i ∈ known) (v : formula i = A) :
    P.val i = eval (P.val 314243) (P.val 333333) A / 12 := by
  rw [computed p _ m, scalar, v]

end Partial
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

variable {P Q : Data}

theorem Fixed.interchange (p : Fixed P) : P.val 314243 = -1 := by
  have hb : P.val 314243 ≠ 0 := P.single (by decide +kernel)
  have h : P.val 342213 * P.val 333233 =
      P.val 334134 * P.val 342213 * P.val 342343 + 0 := P.sparse 334223133
  rw [Partial.value p (i:=342213) (A:=[(-12,1,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333233) (A:=[(-6,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=334134) (A:=[(-12,-1,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=342343) (A:=[(-6,0,0)]) (by decide +kernel) (by decide +kernel)] at h
  norm_num [eval,LaurentTable.weight] at h
  field_simp [hb] at h
  linear_combination -h

theorem Fixed.diagonal_sq (p : Fixed P) : P.val 333333 ^ 2 = 1/4 := by
  have h : P.val 333333 * P.val 343333 =
      P.val 343332 * P.val 323333 * P.val 433323 +
      (P.val 343333 * P.val 333333 * P.val 433333 +
      (P.val 343334 * P.val 343333 * P.val 433343 + 0)) := P.sparse 343333333
  rw [Partial.value p (i:=343333) (A:=[(-12,0,1)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=343332) (A:=[(-12,0,0),(24,0,2)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=323333) (A:=[(-6,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=433323) (A:=[(-12,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=433333) (A:=[(-12,0,1)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=343334) (A:=[(-12,0,1)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=433343) (A:=[(-12,0,1)]) (by decide +kernel) (by decide +kernel)] at h
  norm_num [eval,LaurentTable.weight] at h
  linear_combination -1/2*h

theorem Fixed.diagonal_eq (p : Fixed P) : P.val 444444 = P.val 333333 := by
  rw [Partial.value p (i:=444444) (A:=[(-12,1,1)]) (by decide +kernel) (by decide +kernel),
    p.interchange]
  norm_num [eval,LaurentTable.weight]

theorem Fixed.complete (p : Fixed P) (q : Fixed Q)
    (a : P.val 333333 = Q.val 333333) : P.F = Q.F :=
  p.unique q (p.half.trans q.half.symm) (p.interchange.trans q.interchange.symm) a

end CatLib.RankFive.RepS4
