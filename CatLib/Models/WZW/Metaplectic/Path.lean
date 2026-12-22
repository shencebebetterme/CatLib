/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:32:01 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Chain

/-! # Assembling the vector chain from the two ends and consecutive shifts -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

def blocks (γ : ℕ → L) (m : ℕ) (s r : Finset (L)) (i : ℕ) :=
  if i = 0 then s else if i ≤ m then {γ i} else r

def path (v : L) (γ : ℕ → L) (m : ℕ) (s r : Finset (L))
    (hm : 2 ≤ m) (vf : γ 1 = v) (two : v.qdim = 2)
    (inj : ∀ i j, 1 ≤ i → i < j → j ≤ m → γ i ≠ γ j)
    (first : mass s = 2) (last : r = {γ m} ∨ mass r = 2)
    (left : γ 2 ∉ s) (right : γ (m-1) ∉ r)
    (l : Hits v (γ 1) s) (u : Hits v (γ m) r)
    (e : ∀ i, 1 ≤ i → i < m → mult v (γ i) (γ (i+1)) ≠ 0)
    (self : t.charge k v = v) : Chain v γ m := by
  have zero : blocks γ m s r 0 = s := by simp [blocks]
  have endp : blocks γ m s r (m+1) = r := by simp [blocks]
  have mid (i : ℕ) (p : 1 ≤ i) (q : i ≤ m) : blocks γ m s r i = {γ i} := by
    simp [blocks,q,show i ≠ 0 by omega]
  refine ⟨blocks γ m s r,vf,two,by omega,zero ▸ first,?_,mid,?_,?_,?_⟩
  · rw [endp,mid m (by omega) le_rfl]
    exact last
  · intro i p q
    by_cases z : i = 1
    · subst i
      rw [show 1-1 = 0 by rfl,zero,mid 2 (by decide) hm,disjoint_singleton_right]
      exact left
    rw [mid (i-1) (by omega) (by omega),disjoint_singleton_left]
    by_cases j : i = m
    · rw [j,endp]
      exact right
    rw [mid (i+1) (by omega) (by omega),mem_singleton]
    exact inj _ _ (by omega) (by omega) (by omega)
  · intro i p q
    by_cases z : i = 1
    · subst i
      rw [show 1-1 = 0 by rfl,zero]
      exact l
    rw [mid (i-1) (by omega) (by omega)]
    intro x hx
    rw [mem_singleton.mp hx,mult_reciprocity,self]
    simpa only [Nat.sub_add_cancel p] using e (i-1) (by omega) (by omega)
  · intro i p q
    by_cases z : i = m
    · rw [z,endp]
      exact u
    rw [mid (i+1) (by omega) (by omega)]
    intro x hx
    rw [mem_singleton.mp hx]
    exact e i p (by omega)

end CatLib.WZW.Metaplectic
