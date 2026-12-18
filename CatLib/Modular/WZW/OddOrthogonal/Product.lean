/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:30:42 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Roots

/-! # Vacuum product grouped in strings of consecutive integers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType RootPairing QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ}

namespace Direction

abbrev Rows (n : ℕ) := Fin n ⊕ (Σ i : Fin n, Fin (2*(n-1-i.val)))

def fromRows : Rows n → Direction n
  | .inl i => short (Fin.rev i)
  | .inr ⟨i,k⟩ =>
    if h : k.val < n-1-i.val then
      long i ⟨i.val+k.val+1,by omega⟩ (by simp only [Fin.lt_def];omega) false
    else
      long i ⟨2*n-i.val-k.val-2,by omega⟩ (by simp only [Fin.lt_def];omega) true

def toRows : Direction n → Rows n
  | short i => .inl (Fin.rev i)
  | long i j h false => .inr ⟨i,⟨j.val-i.val-1,by omega⟩⟩
  | long i j h true => .inr ⟨i,⟨2*n-i.val-j.val-2,by omega⟩⟩

def rows : Rows n ≃ Direction n where
  toFun := fromRows
  invFun := toRows
  left_inv := by
    rintro (i|⟨i,k⟩)
    · simp [fromRows,toRows]
    · simp only [fromRows]
      split <;> simp [toRows,Fin.ext_iff] <;> omega
  right_inv := by
    rintro (i|⟨i,j,h,_|_⟩)
    · simp [fromRows,toRows]
    · simp only [toRows,fromRows,dite_eq_left (show j.val-i.val-1 < n-1-i.val by omega)]
      congr 1
      ext
      simp
      omega
    · simp only [toRows,fromRows,dite_eq_right (show ¬ 2*n-i.val-j.val-2 < n-1-i.val by omega)]
      congr 1
      ext
      simp
      omega

variable (hn : 2 ≤ n)
theorem short_row (i : Fin n) (k : ℕ) :
    atVacuum hn k (fromRows (.inl i)).degree = i.val + (1:ℝ)/2 := by
  rw [fromRows,degree,eval_eps]
  have h : ((i.rev.val:ℝ) + i.val) + 1 = n := by
    exact_mod_cast (show i.rev.val + i.val + 1 = n by simp [Fin.rev];omega)
  linarith

theorem long_row (i : Fin n) (j : Fin (2*(n-1-i.val))) (k : ℕ) :
    atVacuum hn k (fromRows (.inr ⟨i,j⟩)).degree = (j.val:ℝ) + 1 := by
  rw [fromRows]
  split
  · simp [degree,step,eval_eps hn]
    ring
  · simp [degree,step,eval_eps hn]
    have h : ((2*n-i.val-j.val-2 : ℕ):ℝ) + i.val + j.val + 2 = 2*n := by
      exact_mod_cast (show 2*n-i.val-j.val-2 + i.val + j.val + 2 = 2*n by omega)
    linarith

end Direction

open Direction
variable (hn : 2 ≤ n)
local notation "T" => B n hn
local instance : Fintype (T).PositiveRoot := (T).positiveRootFintype

theorem vacuum_product {M : Type*} [CommMonoid M] (k : ℕ) (f : ℝ → M) :
    ∏ i, f ((Weight.vacuum (T) k).rootValue i) =
    (∏ i ∈ Finset.range n, f ((i:ℝ) + 1/2)) *
    ∏ i : Fin n, ∏ j ∈ Finset.range (2*(n-1-i.val)), f ((j:ℝ)+1) := by
  rw [← Equiv.prod_comp (rows.trans (Direction.equiv hn))
    (fun i => f ((Weight.vacuum (T) k).rootValue i)),Fintype.prod_sum_type,Fintype.prod_sigma]
  simp only [Equiv.trans_apply,Direction.value hn,show ⇑(rows (n := n)) = fromRows from rfl,
    short_row hn,long_row hn,← Fin.prod_univ_eq_prod_range]

end CatLib.WZW.TypeB
