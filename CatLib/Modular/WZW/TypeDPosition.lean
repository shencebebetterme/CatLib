/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:33:06 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDLetter
public import CatLib.Modular.WZW.CartanFactor
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Doubled orthogonal coordinates in type D

The orthogonal coordinates can be half-integral. Doubling the
coordinates converts the alcove inequalities to integer inequalities.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "L" => Fin n → ℤ
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

theorem spinNode_true : (U).val+1 = n := by simp [spinNode]; omega
theorem spinNode_false : (V).val+2 = n := by simp [spinNode]; omega

/-- The linear map taking a Dynkin weight to its j-th doubled orthogonal coordinate. -/
def doubled (j : Fin n) : (L) →+ ℤ where
  toFun x := ∑ i, ((if j ≤ i then 2 else 0) - (if n ≤ i.val+2 then 1 else 0)) * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

theorem doubled_step (x : L) (j l : Fin n) (h : j.val+1 = l.val) :
    doubled j x - doubled l x = 2*x j := by
  simp only [doubled,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← sum_sub_distrib]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [ite_eq_left le_rfl, ite_eq_right (show ¬ l ≤ j by omega)]
    ring
  intro i _ hi
  have e : (j ≤ i) = (l ≤ i) := propext (by omega)
  simp [e]

theorem doubled_last (x : L) : doubled (U) x = x (U) - x (V) := by
  have hu := spinNode_true hn
  have hv := spinNode_false hn
  have e (i : Fin n) :
      ((if (U) ≤ i then (2 : ℤ) else 0) - (if n ≤ i.val+2 then 1 else 0)) * x i =
        (if i = (U) then x (U) else 0) - (if i = (V) then x (V) else 0) := by
    by_cases h : i = (U)
    · subst i
      simp [show n ≤ (U).val+2 by omega, show (U) ≠ (V) by omega]
    by_cases hi : i = (V)
    · subst i
      simp [h,hv,show ¬ (U) ≤ (V) by omega]
    simp [h,hi,show ¬ (U) ≤ i by omega, show ¬n ≤ i.val+2 by omega]
  simp only [doubled, AddMonoidHom.coe_mk,ZeroHom.coe_mk,e,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]

theorem doubled_first (x : L) (j l : Fin n) (hj : j.val = 0) (hl : l.val = 1) :
    doubled j x + doubled l x = 2*(T).signedLevel x := by
  simp only [doubled,signedLevel,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [comark]
  split_ifs <;> omega

theorem doubled_ext (x : L) (f : Fin n → ℤ)
    (h : ∀ j l : Fin n, j.val+1 = l.val → f j - f l = 2*x j)
    (he : f (U) = x (U) - x (V)) (j : Fin n) : doubled j x = f j := by
  suffices ∀ m : ℕ, ∀ i : Fin n, n ≤ i.val + m → doubled i x = f i from this n j (by omega)
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have hu := spinNode_true hn
    by_cases e : i = (U)
    · rw [e,doubled_last hn, he]
    let l : Fin n := ⟨i.val+1,by omega⟩
    have hl : i.val+1 = l.val := rfl
    have := ih l (by omega)
    have := h i l hl
    have := doubled_step x i l hl
    omega

include hn in
theorem doubled_eps (j l : Fin n) : doubled l (eps j) = if l = j then 2 else 0 := by
  refine doubled_ext hn _ (fun i => if i = j then 2 else 0) ?_ ?_ l
  · intro a b h
    simp only [eps]
    split_ifs <;> omega
  · have := spinNode_true hn
    have := spinNode_false hn
    simp only [eps]
    split_ifs <;> omega

/-- The orthogonal coordinates of a shifted label, multiplied by two. -/
def position (_hn : 4 ≤ n) (a : Fin n → ℕ) (j : Fin n) : ℤ := doubled j (fun i => (a i : ℤ)+1)

theorem position_step (a : Fin n → ℕ) (j l : Fin n) (h : j.val+1 = l.val) :
    position hn a j - position hn a l = 2*((a j : ℤ)+1) :=
  doubled_step _ j l h

theorem position_last (a : Fin n → ℕ) :
    position hn a (V) + position hn a (U) = 2*((a (U) : ℤ)+1) := by
  have := spinNode_true hn
  have := spinNode_false hn
  have h := position_step hn a (V) (U) (by omega)
  unfold position at *
  rw [doubled_last hn] at *
  omega

theorem position_gap (a : Fin n → ℕ) {i j : Fin n} (e : i < j) :
    position hn a j + 2 ≤ position hn a i := by
  let m := j.val - i.val
  suffices ∀ d, ∀ l : Fin n, i < l → l.val ≤ i.val+d →
      position hn a l + 2 ≤ position hn a i from this m j e (by omega)
  intro d
  induction d with
  | zero => intro l h g; omega
  | succ d ih =>
    intro l h g
    let p : Fin n := ⟨l.val-1,by omega⟩
    have hp : p.val+1 = l.val := by dsimp [p]; omega
    have := position_step hn a p l hp
    rcases lt_or_eq_of_le (show i ≤ p by omega) with hl|hl
    · have := ih p hl (by omega)
      omega
    rw [hl]
    omega

theorem position_pair_bounds {k : ℕ} (a : Weight (T) k) (i j : Fin n) (h : i < j) :
    (2 ≤ position hn a.val i + position hn a.val j ∧
      position hn a.val i + position hn a.val j ≤ 2*((T).shiftedLevel k : ℤ) - 2) ∧
    (2 ≤ position hn a.val i - position hn a.val j ∧
      position hn a.val i - position hn a.val j ≤ 2*((T).shiftedLevel k : ℤ) - 2) := by
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have hp : p.val = 0 := rfl
  have hq : q.val = 1 := rfl
  have hu := spinNode_true hn
  have hv := spinNode_false hn
  have mono (x y : Fin n) (h : x ≤ y) : position hn a.val y ≤ position hn a.val x := by
    rcases h.eq_or_lt with rfl|he
    · exact le_rfl
    have := position_gap hn a.val he
    omega
  have ep := mono p i (by omega)
  have eq := mono q j (by omega)
  have ev := mono i (V) (by omega)
  have eu := mono j (U) (by omega)
  have er := mono q (V) (by omega)
  have eh := position_last hn a.val
  have hh := position_gap hn a.val h
  have top : position hn a.val p + position hn a.val q ≤ 2*((T).shiftedLevel k : ℤ) - 2 := by
    unfold position
    rw [doubled_first hn _ p q hp hq]
    have e : (T).signedLevel (fun i => (a.val i : ℤ)+1) =
        (↑((T).level a.val + ∑ i, (T).comark i) : ℤ) := by
      simp [signedLevel, level, mul_add, sum_add_distrib, mul_comm]
    rw [e, shiftedLevel,dualCoxeter]
    have := a.property
    omega
  omega

theorem position_shift (a b : Fin n → ℕ) (j : Bool × Fin n)
    (h : (fun l => (b l : ℤ)) = (fun l => (a l : ℤ)) + step j) (l : Fin n) :
    position hn b l = position hn a l + if l = j.2 then (if j.1 then 2 else -2) else 0 := by
  have he : (fun i => (b i : ℤ)+1) = (fun i => (a i : ℤ)+1) + step j := by
    ext i
    have g := congrFun h i
    simp only [Pi.add_apply] at g ⊢
    rw [g, add_right_comm]
  unfold position
  rw [he, map_add]
  cases j with
  | mk s j =>
    cases s <;> simp [step,doubled_eps hn]
    split <;> rfl

end CatLib.WZW.TypeD
