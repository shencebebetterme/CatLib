/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:27:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortGraph
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # The weight string of the odd orthogonal vector representation

The successive arrows have colours 0 through n−1, followed by the same
colours in reverse order. The central letter is the zero weight and both
arrows leaving it carry the coefficient [2] of the short node.
-/

@[expose] public section
namespace CatLib.QuantumGroup.OddVector
open Lusztig ShortGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ}
local notation "L" => Fin (2*n+1)

def short (hn : 2 ≤ n) : Fin n := ⟨n-1,by omega⟩

def label (a : Fin (2*n+1)) (i : Fin n) : ℤ :=
  if a.val = n then 0
  else if a.val = i.val ∨ a.val + i.val + 1 = 2*n then
    if i.val+1 = n then 2 else 1
  else if a.val = i.val + 1 ∨ a.val + i.val = 2*n then
    if i.val+1 = n then -2 else -1
  else 0

def graph (hn : 2 ≤ n) : ShortGraph (Fin n) (Fin (2*n+1)) where
  short := short hn
  label := label
  arrow s i a := match s with
    | .pos => if h : a.val = i.val+1 ∨ a.val+i.val = 2*n then
        some (⟨a.val-1,by omega⟩,if a.val = n then 1 else 0) else none
    | .neg => if h : a.val = i.val ∨ a.val+i.val+1 = 2*n then
        some (⟨a.val+1,by omega⟩,if a.val = n then 1 else 0) else none

variable (hn : 2 ≤ n)
local notation "G" => graph hn

theorem row (i j : Fin n) (a b : Fin (2*n+1)) (ab : a.val + 1 = b.val)
    (edge : a.val = i.val ∨ a.val + i.val + 1 = 2*n) :
    label a j - label b j = CartanMatrix.B n i j := by
  simp only [label,CartanMatrix.B,Matrix.of_apply,Fin.ext_iff]
  split_ifs <;> omega

theorem coord (s : Half) (i : Fin n) (a : Fin (2*n+1)) (j : Fin n) :
    ((G).arrow s i a).map (fun b => (G).label b.1 j) =
      ((G).arrow s i a).map (fun _ => (G).label a j +
        match s with | .pos => CartanMatrix.B n i j | .neg => -CartanMatrix.B n i j) := by
  cases s <;> simp only [graph] <;> split <;> simp only [Option.map_some,Option.map_none,
    Option.some.injEq]
  · rename_i h
    have e := row i j ⟨a.val-1,by omega⟩ a (by dsimp; omega) (by dsimp; omega)
    omega
  rename_i h
  have e := row i j a ⟨a.val+1,by omega⟩ rfl h
  omega

def link (s : Half) (i : Fin n) (a b : Fin (2*n+1)) : Prop :=
  match s with
  | .pos => a.val = b.val + 1 ∧ (a.val = i.val+1 ∨ a.val+i.val = 2*n)
  | .neg => b.val = a.val + 1 ∧ (a.val = i.val ∨ a.val+i.val+1 = 2*n)

theorem arrow (s : Half) (i : Fin n) (a b : Fin (2*n+1)) (m : ℕ) :
    (G).arrow s i a = some (b,m) ↔ link s i a b ∧ m = if a.val = n then 1 else 0 := by
  cases s <;> simp only [graph,link] <;> split <;>
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,reduceCtorEq] <;> simp_all <;> omega

theorem follow (s : Half) (i : Fin n) (x : State (Fin (2*n+1)))
    (nz : (G).step s i x ≠ none) :
    ∃ a b r m, x = some (a,r) ∧ (G).arrow s i a = some (b,m) ∧
      (G).step s i x = some (b,r+m) := by
  obtain _|⟨a,r⟩ := x
  · exact (nz rfl).elim
  cases e : (G).arrow s i a with
  | none => simp [step,e,scale] at nz
  | some y =>
    obtain ⟨b,m⟩ := y
    exact ⟨a,b,r,m,rfl,e,by simp [step,e,scale]⟩

end CatLib.QuantumGroup.OddVector
