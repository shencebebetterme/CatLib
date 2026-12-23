/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:23:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Minuscule
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # Defining minuscule orbits for the classical quantum groups -/

@[expose] public section
namespace CatLib.QuantumGroup.MinusculeOrbit
set_option maxHeartbeats 1000000
variable {n : ℕ}

def diff (x i : ℕ) : ℤ :=
  if x = i then 1 else if x = i+1 then -1 else 0

theorem diff_inj {x y : Fin (n+1)}
    (h : ∀ i : Fin n, diff x.val i.val = diff y.val i.val) : x = y := by
  by_cases hx : x.val < n
  · have e := h ⟨x.val,hx⟩
    simp only [diff] at e
    split_ifs at e <;> omega
  by_cases hy : y.val < n
  · have e := h ⟨y.val,hy⟩
    simp only [diff] at e
    split_ifs at e <;> omega
  omega

def vectorA (n : ℕ) : MinusculeOrbit (CartanMatrix.A n) (Fin (n+1)) where
  label := ⟨fun x i => diff x.val i.val,fun _ _ e => diff_inj (congrFun e)⟩
  reflect i := Equiv.swap i.castSucc i.succ
  coord i x j := by
    change diff (Equiv.swap i.castSucc i.succ x).val j.val =
      diff x.val j.val - diff x.val i.val * CartanMatrix.A n j i
    simp only [Equiv.swap_apply_def,Fin.ext_iff,Fin.val_castSucc,
      Fin.val_succ,CartanMatrix.A,Matrix.of_apply]
    split_ifs <;> simp only [Fin.val_succ,Fin.val_castSucc,diff] <;> split_ifs <;> omega
  bound x i := by
    change -1 ≤ diff x.val i.val ∧ diff x.val i.val ≤ 1
    unfold diff
    split_ifs <;> omega

theorem vectorA_connected (p : Fin (n+1) → Prop) (start : p (Fin.last n))
    (step : ∀ i b, p b → p ((vectorA n).reflect i b)) : ∀ b, p b := by
  refine Fin.reverseInduction start ?_
  intro i h
  simpa [vectorA] using step i i.succ h

theorem vectorA_low (i : Fin n) : (vectorA n).label (Fin.last n) i ≤ 0 := by
  simp [vectorA,diff]
  split_ifs <;> omega

theorem vectorA_edge (hn : 1 ≤ n) : ∃ i, (vectorA n).label (Fin.last n) i = -1 := by
  refine ⟨⟨n-1,by omega⟩,?_⟩
  simp [vectorA,diff]
  split_ifs <;> omega

/- Signed letters. The terminal reflection changes the sign, with a
swap of the final two letters in the even orthogonal case. -/
namespace Signed
variable (fork : Bool)

def entry (n x j : ℕ) : ℤ :=
  if fork ∧ x+2 = n ∧ j+1 = n then 1 else diff x j

def matrix (n : ℕ) := if fork then CartanMatrix.D n else CartanMatrix.C n

def lastMate (n : ℕ) := if fork then n-2 else n-1

theorem row (hn : 4 ≤ n ∨ fork = false) (i j : Fin n) :
    matrix fork n i j = entry fork n i.val j.val -
      (if i.val + 1 < n then entry fork n (i.val+1) j.val
       else -entry fork n (lastMate fork n) j.val) := by
  cases fork
  · simp only [matrix,Bool.false_eq_true,ite_false,CartanMatrix.C,Matrix.of_apply,
      Fin.ext_iff,lastMate,entry,false_and,diff]
    split_ifs <;> omega
  · simp only [matrix,ite_true,CartanMatrix.D,Matrix.of_apply,Fin.ext_iff,lastMate,entry,
      true_and,diff]
    split_ifs <;> omega

def label (b : Bool × Fin n) (i : Fin n) : ℤ :=
  if b.1 then entry fork n b.2.val i.val else -entry fork n b.2.val i.val

theorem inj : Function.Injective (label (n := n) fork) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have e := congrFun h x
  have f := congrFun h y
  cases a <;> cases b <;> simp only [label,entry,diff,ite_true,Bool.false_eq_true,ite_false,
    Prod.mk.injEq,true_and,Fin.ext_iff] at e f ⊢ <;> split_ifs at e f <;> omega

def mate (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val+1,h⟩ else
    ⟨lastMate fork n,by unfold lastMate; split <;> omega⟩

def turn (i : Fin n) (s : Bool) := if i.val + 1 < n then s else !s

def move (i : Fin n) (b : Bool × Fin n) : Bool × Fin n :=
  if b.2 = i then (turn i b.1,mate fork i)
  else if b.2 = mate fork i then (turn i b.1,i) else b

theorem column (x i : Fin n) :
    entry fork n x.val i.val =
      if x = i then 1 else if x = mate fork i then
        (if i.val+1 < n then -1 else 1) else 0 := by
  cases fork <;> simp only [entry,diff,Fin.ext_iff,mate,lastMate,Bool.false_eq_true,
    ite_false,ite_true,true_and,false_and]
  all_goals split_ifs <;> (try dsimp only) <;> omega

theorem coord (hn : 4 ≤ n ∨ fork = false) (i : Fin n) (b : Bool × Fin n) (j : Fin n) :
    label fork (move fork i b) j =
      label fork b j - label fork b i * matrix fork n i j := by
  obtain ⟨s,x⟩ := b
  rw [row fork hn]
  simp only [move,label,column fork x i]
  by_cases h : i.val + 1 < n
  · cases s <;> simp [turn,h] <;> split_ifs <;> simp_all [mate] <;> ring
  cases s <;> simp [turn,h,mate] <;> split_ifs <;> simp_all

def vector (hn : 4 ≤ n ∨ fork = false) :
    MinusculeOrbit (matrix fork n).transpose (Bool × Fin n) where
  label := ⟨label fork, inj fork⟩
  reflect := move fork
  coord := coord fork hn
  bound b i := by
    change -1 ≤ label fork b i ∧ label fork b i ≤ 1
    simp only [label,entry,diff]
    split_ifs <;> omega

end Signed
end CatLib.QuantumGroup.MinusculeOrbit
