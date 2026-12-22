/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:29:15 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.DihedralPair
public import CatLib.GroupTheory.Dihedral.Rotations

/-! # Restriction to either Klein subgroup of the group of order eight -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup ScalarCocycle
open scoped IsMulCommutative
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
local notation "D" => DihedralGroup 4
local notation "z" => (r 2 : DihedralGroup 4)

theorem commuting_reflection (i : ZMod 4) (x : D) (e : x*sr i=sr i*x) :
    x=1 ∨ x=sr i ∨ x=z ∨ x=sr i*z := by
  revert e
  cases x with
  | r j | sr j => fin_cases i <;> fin_cases j <;> decide

variable (H : Subgroup (DihedralGroup 4)) [IsMulCommutative H]

theorem klein (nc : ¬IsCyclic H) :
    ∃ i : ZMod 4, sr i ∈ H ∧ z ∈ H ∧
      ∀ x, x ∈ H ↔ x=1 ∨ x=sr i ∨ x=z ∨ x=sr i*z := by
  have ne : ¬H ≤ rotations 4 := fun h => nc (Subgroup.isCyclic_of_le h)
  obtain ⟨x,hx,n⟩ := Set.not_subset.mp ne
  cases x with
  | r i => exact (n (mem_rotations i)).elim
  | sr i =>
    have l (x : D) (a : x ∈ H) := commuting_reflection i x
      (congrArg Subtype.val (mul_comm (⟨_,a⟩ : H) ⟨_,hx⟩))
    have hz : z ∈ H := by
      by_contra hn
      apply nc
      apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers (sr i))
      intro u hu
      rcases l u hu with rfl|rfl|rfl|rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
      · contradiction
      · exact (hn ((H.mul_mem_cancel_left hx).mp hu)).elim
    refine ⟨i,hx,hz,fun x => ⟨l x,?_⟩⟩
    rintro (rfl|rfl|rfl|rfl)
    · exact H.one_mem
    · exact hx
    · exact hz
    · exact H.mul_mem hx hz

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- Nikshych–Riepel, Lemma 9.2. -/
theorem klein_bijective (nc : ¬IsCyclic H) :
    Function.Bijective (restriction (k := k) H.subtype) := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨i,hi,hz,m⟩ := klein H nc
  have t : Detects k (H.subtype ⟨sr i,hi⟩) (H.subtype ⟨z,hz⟩) := detects_pair k (n := 2) i
  apply t.bijective
  · intro x
    rcases (m x).mp x.property with h|h|h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (.inl (Subtype.ext h)))
    · exact .inr (.inr (.inr (Subtype.ext h)))
  · exact Subtype.ext (by decide : (z)*(z)=1)

def kleinEquiv (nc : ¬IsCyclic H) : ScalarH2 (D) kˣ ≃* ScalarH2 H kˣ :=
  MulEquiv.ofBijective _ (klein_bijective H k nc)

end CatLib.Dihedral