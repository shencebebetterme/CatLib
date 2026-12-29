/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:23:52 +08:00
-/
module

public import CatLib.Models.RankFive.ClassCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Tactic.FinCases

/-! # Conjugacy class counts of the two permutation groups of rank five

The symmetric group on four letters and the alternating group on five
letters both have five conjugacy classes. We count commuting pairs on
explicit coordinates. For the latter group the images of the first
three letters determine the last two by parity.
-/

@[expose] public section
namespace CatLib.RankFive
open Equiv Equiv.Perm

private def perm4 (i : Fin 24) : Perm (Fin 4) :=
  swap 0 ⟨i.val/6,by omega⟩ * swap 1 ⟨i.val/2%3+1,by omega⟩ *
    swap 2 ⟨i.val%2+2,by omega⟩

private def perm5 (i : Fin 60) : Perm (Fin 5) :=
  let x : Fin 5 := ⟨i.val/12,by omega⟩
  let y : Fin 5 := ⟨i.val/3%4+1,by omega⟩
  let z : Fin 5 := ⟨i.val%3+2,by omega⟩
  let even := (decide (x = 0)) ^^ (decide (y = 1)) ^^ (decide (z = 2))
  swap 0 x * swap 1 y * swap 2 z * (if even then 1 else swap 3 4)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private theorem inject4 : ∀ i j, (∀ k, perm4 i k = perm4 j k) → i = j := by decide +kernel
private theorem inject5 : ∀ i j, (∀ k, perm5 i k = perm5 j k) → i = j := by decide +kernel

private def pairs {n m : ℕ} (f : Fin n → Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => ∀ k, f p.1 (f p.2 k) = f p.2 (f p.1 k)).card

private theorem commute4 : pairs perm4 = 120 := by decide +kernel
private theorem commute5 : pairs perm5 = 300 := by decide +kernel

private theorem perm5_even (i : Fin 60) : perm5 i ∈ alternatingGroup (Fin 5) := by
  have aux (x y z : Fin 5) :
      swap 0 x * swap 1 y * swap 2 z *
       (if decide (x = 0) ^^ decide (y = 1) ^^ decide (z = 2) then 1 else swap 3 4)
        ∈ alternatingGroup (Fin 5) := by
    by_cases hx : x = 0 <;> by_cases hy : y = 1 <;> by_cases hz : z = 2 <;>
      simp [mem_alternatingGroup,sign_swap',hx,hy,hz,Ne.symm]
  exact aux _ _ _

theorem classNumber_symmetric_four : Nat.card (ConjClasses (Perm (Fin 4))) = 5 := by
  let e := Equiv.ofBijective perm4 ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j h => inject4 i j (fun k => congrArg (fun p : Perm (Fin 4) => p k) h),by
      rw [Fintype.card_fin,Fintype.card_perm,Fintype.card_fin]; decide⟩)
  apply classNumber_of_coordinates e
    (fun p => ∀ k, perm4 p.1 (perm4 p.2 k) = perm4 p.2 (perm4 p.1 k))
  · exact fun _ _ => ⟨fun h => Equiv.ext h, fun h k =>
      congrArg (fun p : Perm (Fin 4) => p k) h.eq⟩
  · rw [Fintype.card_fin]
    exact commute4

theorem classNumber_alternating_five :
    Nat.card (ConjClasses (alternatingGroup (Fin 5))) = 5 := by
  let f : Fin 60 → alternatingGroup (Fin 5) := fun i => ⟨perm5 i,perm5_even i⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j h => inject5 i j (fun k => congrArg (fun p : alternatingGroup (Fin 5) => p.val k) h),by
      rw [Fintype.card_fin,card_alternatingGroup,Fintype.card_fin]; decide⟩)
  apply classNumber_of_coordinates e
    (fun p => ∀ k, perm5 p.1 (perm5 p.2 k) = perm5 p.2 (perm5 p.1 k))
  · exact fun _ _ => ⟨fun h => Subtype.ext (Equiv.ext h), fun h k =>
      congrArg (fun p : alternatingGroup (Fin 5) => p.val k) h.eq⟩
  · rw [Fintype.card_fin]
    exact commute5

end CatLib.RankFive
