/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:53:18 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBColumnPosition
public import CatLib.Modular.WZW.TypeBRegion
public import CatLib.Modular.WZW.TypeBKernelShift

/-! # Level-one vector tests on type B columns

In the shifted coordinate list an exterior column replaces a single
entry by the next affine position. At level one that extra position
has the same reciprocal sum as the first vacuum entry. This changes
the vector character for every column of size at least two.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "E" => exterior hn (k := 2) le_rfl

private def pairSum (m : ℕ) : ℂ := halfStep hn 1 ^ (2*m+1) + (halfStep hn 1 ^ (2*m+1))⁻¹

private theorem exterior_y (r : ℕ) (hr : r ≤ n) (j : Fin n) :
    y hn 1 ((E) r).val j = pairSum hn (n-1-j.val + if j.val < r then 1 else 0) := by
  rw [y,letter_exterior hn le_rfl 1 r hr j]
  rfl

private theorem empty_column : ((E) 0).val = 0 := by
  ext i
  simp only [exterior,exteriorLabel,rank,Pi.zero_apply]
  split_ifs <;> omega

private theorem pairSum_top : pairSum hn n = pairSum hn (n-1) := by
  have e : halfStep hn 1 ^ (2*n+1) * halfStep hn 1 ^ (2*(n-1)+1) = 1 := by
    rw [← pow_add, show (2*n+1) + (2*(n-1)+1) = 2*(T).shiftedLevel 1 by
      rw [shiftedLevel, dualCoxeter_B]; omega]
    exact (halfStep_primitive hn 1).pow_eq_one
  rw [pairSum, pairSum, eq_inv_of_mul_eq_one_left e, inv_inv, add_comm]

private theorem sum_exterior (r : ℕ) (hr : r ≤ n) :
    (∑ j, y hn 1 ((E) r).val j) - (∑ j, y hn 1 0 j) =
      pairSum hn n - pairSum hn (n-r) := by
  induction r with
  | zero => simp [empty_column hn]
  | succ r ih =>
    let i : Fin n := ⟨r,hr⟩
    have e : (∑ j, y hn 1 ((E) (r+1)).val j) - (∑ j, y hn 1 ((E) r).val j) =
        pairSum hn (n-r) - pairSum hn (n-(r+1)) := by
      rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
      · rw [exterior_y hn _ hr, exterior_y hn _ (by omega)]
        dsimp only [i]
        rw [ite_eq_left (show r < r+1 by omega), ite_eq_right (lt_irrefl r), add_zero,
          show n-1-r+1 = n-r by omega, show n-1-r = n-(r+1) by omega]
      · intro j _ hj
        exact sub_eq_zero.mpr (y_shift_other hn 1 _ _ (true,i)
          (exterior_succ_degree hn le_rfl i) j hj)
    rw [← sub_add_sub_cancel _ (∑ j, y hn 1 ((E) r).val j) _, e, ih (by omega)]
    abel

theorem sum_column_ne (r : ℕ) (h₂ : 2 ≤ r) (hr : r ≤ n) :
    (∑ j, y hn 1 ((E) r).val j) ≠ ∑ j, y hn 1 0 j := by
  intro he
  have e := sum_exterior hn r hr
  rw [he,sub_self,eq_comm,sub_eq_zero,pairSum_top hn] at e
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨r-1,by omega⟩
  have hne : i ≠ j := fun h => by have : 0 = r-1 := congrArg Fin.val h; omega
  apply hne
  apply y_injective hn 1 (Weight.vacuum (T) 1)
  change y hn 1 0 i = y hn 1 0 j
  rw [← empty_column hn,exterior_y hn 0 (by omega),exterior_y hn 0 (by omega)]
  simpa [i,j,show n-1-(r-1) = n-r by omega] using e

theorem column_even (r : ℕ) :
    (-1 : ℂ) ^ (((E) r).val (spinNode hn)) = 1 := by
  simp only [exterior,exteriorLabel,rank,spinNode_last hn,ite_true]
  split <;> norm_num

theorem first_eq_level (x : Weight (T) 2) (p : Fin n) (hp : p.val = 0) (hx : x.val p = 0) :
    first n x.degree = ((T).level x.val : ℤ) := by
  change (∑ i : Fin n, firstEntry i * (x.val i : ℤ)) = _
  rw [level,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : i = p
  · subst i
    simp [hx]
  have h : i.val ≠ 0 := fun h => he (Fin.ext (h.trans hp.symm))
  rw [Nat.cast_mul]
  simp only [firstEntry,comark]
  split_ifs <;> omega

end CatLib.WZW.TypeB
