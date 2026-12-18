/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:03:57 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.SmallOrders
public import CatLib.FusionCategory.PrimeDegrees.Burnside
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-! # The four exceptional orders for the two small-dimension bounds -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C] {p : ℕ}
open FusionCenter

def Exceptional (n : ℕ) : Prop := n = 900 ∨ n = 1764 ∨ n = 11025 ∨ n = 27225

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem Exceptional.solvable {n : ℕ} (h : Exceptional n)
    (G : Type*) [Group G] [Finite G] (dv : Nat.card G ^ 2 ∣ n) : Group.IsSolvable G := by
  have aux {m : ℕ} (sq : Squarefree m) (d : Nat.card G ^ 2 ∣ m ^ 2) : Group.IsSolvable G := by
    let : IsZGroup G := IsZGroup.of_squarefree (sq.squarefree_of_dvd
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp d))
    infer_instance
  have test {m : ℕ} (l : 0 < m ∧ m ≤ 165)
      (e : ∀ i : Fin 14, i.val * i.val ∣ m → i.val = 1) : Squarefree m := by
    intro i hi
    have le := Nat.le_of_dvd l.1 hi
    exact Nat.isUnit_iff.mpr (e ⟨i,by nlinarith [l.2]⟩ hi)
  rcases h with rfl|rfl|rfl|rfl
  · exact aux (m := 30) (test (by decide) (by decide +kernel)) dv
  · exact aux (m := 42) (test (by decide) (by decide +kernel)) dv
  · exact aux (m := 105) (test (by decide) (by decide +kernel)) dv
  · exact aux (m := 165) (test (by decide) (by decide +kernel)) dv

theorem Exceptional.odd_divisor {n d : ℕ} (h : Exceptional n) (even : 2 ∣ n)
    (odd : Odd d) (ne : d ≠ 1) (dv : d^2 ∣ n) (small : 4 * d^2 < n) : d.Prime := by
  have bound := Nat.le_of_dvd (show 0 < n by rcases h with rfl|rfl|rfl|rfl <;> decide) dv
  have hi : d < 22 := by rcases h with rfl|rfl|rfl|rfl <;> first | omega | nlinarith
  have cases : ∀ i : Fin 22, i.val % 2 = 1 → i.val ≠ 1 →
      (i.val^2 ∣ 900 ∧ 4*i.val^2 < 900 ∨ i.val^2 ∣ 1764 ∧ 4*i.val^2 < 1764) →
      i.val.Prime := by decide +kernel
  apply cases ⟨d,hi⟩ (Nat.odd_iff.mp odd) ne
  rcases h with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨dv,small⟩
  · exact Or.inr ⟨dv,small⟩
  · omega
  · omega

private theorem count {I : Type*} (d : I → ℕ) (s : Finset I) {a b c : ℕ}
    (h : ∀ i ∈ s, d i = a ∨ d i = b ∨ d i = c) :
    ∃ x y z : ℕ, ∑ i ∈ s, d i ^ 2 = a^2*x + b^2*y + c^2*z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,y,z,e⟩ := ih fun j hj => h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,e]
    rcases h i (Finset.mem_insert_self ..) with e|e|e
    · exact ⟨x+1,y,z,by rw [e]; ring⟩
    · exact ⟨x,y+1,z,by rw [e]; ring⟩
    · exact ⟨x,y,z+1,by rw [e]; ring⟩

/-- The sum of all squared degrees except the unit would have to be a
nonnegative combination of three squares. -/
theorem Exceptional.no_sum {n m : ℕ} (h : Exceptional n) (dvd : m ∣ n) (gt : 1 < m)
    {I : Type*} (d : I → ℕ) (s : Finset I) (sum : m = 1 + ∑ i ∈ s, d i ^ 2)
    (allow : ∀ i ∈ s, d i ≠ 1 ∧ ¬ (d i).Prime ∧ d i ^ 2 < n ∧ d i ^ 2 ∣ n) : False := by
  have aux {a b c : ℕ} (cases : ∀ j : Fin 166, j.val ≠ 1 → ¬ j.val.Prime →
      j.val^2 < n → j.val^2 ∣ n → j.val = a ∨ j.val = b ∨ j.val = c) :
      ∃ x y z : ℕ, m = 1 + (a^2*x + b^2*y + c^2*z) := by
    rw [sum]
    obtain ⟨x,y,z,e⟩ := count d s (a := a) (b := b) (c := c) (by
      intro i hi
      obtain ⟨ne,np,lt,dv⟩ := allow i hi
      have lo : d i < 166 := by rcases h with rfl|rfl|rfl|rfl <;> nlinarith
      exact cases ⟨d i,lo⟩ ne np lt dv)
    exact ⟨x,y,z,by rw [e]⟩
  obtain ⟨k,e⟩ := dvd
  rcases h with rfl|rfl|rfl|rfl
  · obtain ⟨x,y,z,f⟩ := aux (a := 6) (b := 10) (c := 15) (by decide +kernel)
    norm_num at f
    have lo : 37 ≤ m := by
      have : 1 ≤ x + y + z := by omega
      omega
    have hi : k ≤ 24 := by nlinarith
    interval_cases k <;> omega
  · obtain ⟨x,y,z,f⟩ := aux (a := 6) (b := 14) (c := 21) (by decide +kernel)
    norm_num at f
    have lo : 37 ≤ m := by
      have : 1 ≤ x + y + z := by omega
      omega
    have hi : k ≤ 47 := by nlinarith
    interval_cases k <;> omega
  · obtain ⟨x,y,z,f⟩ := aux (a := 15) (b := 21) (c := 35) (by decide +kernel)
    norm_num at f
    have lo : 226 ≤ m := by
      have : 1 ≤ x + y + z := by omega
      omega
    have hi : k ≤ 48 := by nlinarith
    interval_cases k <;> omega
  · obtain ⟨x,y,z,f⟩ := aux (a := 15) (b := 33) (c := 55) (by decide +kernel)
    norm_num at f
    have lo : 226 ≤ m := by
      have : 1 ≤ x + y + z := by omega
      omega
    have hi : k ≤ 120 := by nlinarith
    interval_cases k <;> omega

end CatLib.PrimeDegrees
