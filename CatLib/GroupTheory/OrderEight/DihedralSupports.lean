/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:36:37 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.DihedralOuter

/-! # Normal abelian subgroups of the group of the square -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup ScalarCocycle
open scoped IsMulCommutative
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation "D" => DihedralGroup 4
local notation "z" => (r 2 : DihedralGroup 4)
local notation "τ" => translation (1 : ZMod 4)

def parity : (D) → (D)
  | r i | sr i => if i+i=0 then 1 else sr 1

def parityMap : (D) →* (D) :=
  MonoidHom.mk' parity (by
    rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> decide)

abbrev evenKlein := parityMap.ker
abbrev oddKlein := evenKlein.comap (τ).toMonoidHom

theorem parity_idem (x : D) : parityMap (parityMap x) = parityMap x := by
  cases x with
  | r i | sr i => fin_cases i <;> decide

theorem even_mem (x : D) : x ∈ evenKlein ↔ x=1 ∨ x=sr 0 ∨ x=z ∨ x=sr 0*z := by
  rw [evenKlein,MonoidHom.mem_ker]
  cases x with
  | r i | sr i => fin_cases i <;> decide

instance even_comm : IsMulCommutative evenKlein := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  change a.val*b.val = b.val*a.val
  rcases (even_mem _).mp a.property with e|e|e|e <;>
    rcases (even_mem _).mp b.property with f|f|f|f <;> rw [e,f] <;> decide

theorem odd_mem (x : D) : x ∈ oddKlein ↔ x=1 ∨ x=sr 1 ∨ x=z ∨ x=sr 1*z := by
  change (τ) x ∈ evenKlein ↔ _
  rw [even_mem]
  cases x with
  | r i | sr i => fin_cases i <;> decide

theorem two_klein : oddKlein ≠ evenKlein := by
  intro h
  have e : sr 0 ∈ oddKlein := h.symm ▸ (even_mem _).mpr (.inr (.inl rfl))
  rw [odd_mem] at e
  exact absurd e (by decide)

theorem preserves_rotation (p : MulAut (D)) (x : D) :
    p x ∈ rotations 4 ↔ x ∈ rotations 4 := by
  have h (t : MulAut (D)) : ∀ a ∈ rotations 4, t a ∈ rotations 4 := by
    change rotations 4 ≤ (rotations 4).comap t.toMonoidHom
    apply Subgroup.zpowers_le.mpr
    change t (r 1) ∈ rotations 4
    have e := t.orderOf_eq (r 1)
    rw [orderOf_r_one] at e
    cases q : t (r 1) with
    | r i => exact mem_rotations i
    | sr i => rw [q,orderOf_sr] at e; contradiction
  exact ⟨fun e => (p.symm_apply_apply x) ▸ h p.symm _ e,h p x⟩

theorem supports (H : Subgroup (DihedralGroup 4)) [hn : H.Normal] [IsMulCommutative H] :
    H=⊥ ∨ (∀ x, x ∈ H ↔ x=1 ∨ x=z) ∨ H=rotations 4 ∨ H=evenKlein ∨ H=oddKlein := by
  by_cases l : H ≤ rotations 4
  · by_cases h : r 1 ∈ H
    · exact .inr (.inr (.inl (le_antisymm l (Subgroup.zpowers_le.mpr h))))
    have t (x : D) (e : x ∈ H) : x=1 ∨ x=z := by
      obtain ⟨i,rfl⟩ := (rotation_iff _).mp (l e)
      have d (i : ZMod 4) : r i = (1 : D) ∨ r i=z ∨ r i=r 1 ∨ (r i)⁻¹=r 1 := by
        fin_cases i <;> decide
      rcases d i with u|u|u|u
      · exact .inl u
      · exact .inr u
      · exact (h (u ▸ e)).elim
      · exact (h (u ▸ H.inv_mem e)).elim
    by_cases v : z ∈ H
    · refine .inr (.inl (fun x => ⟨t x,?_⟩))
      rintro (rfl|rfl)
      · exact H.one_mem
      · exact v
    left
    exact eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr ((t x hx).resolve_right fun e => v (e ▸ hx))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp l
  cases x with
  | r i => exact (nx (mem_rotations i)).elim
  | sr i =>
    have u := H.mul_mem hx (hn.conj_mem _ hx (r 1))
    have hz : z ∈ H := by
      rwa [show sr i * (r 1 * sr i * (r 1)⁻¹) = z by fin_cases i <;> decide] at u
    have m (x) : x ∈ H ↔ x=1 ∨ x=sr i ∨ x=z ∨ x=sr i*z := by
      refine ⟨fun f => commuting_reflection i x (congrArg Subtype.val
        (mul_comm (⟨x,f⟩ : H) ⟨_,hx⟩)),?_⟩
      rintro (rfl|rfl|rfl|rfl)
      · exact H.one_mem
      · exact hx
      · exact hz
      · exact H.mul_mem hx hz
    right; right; right
    fin_cases i
    · left; ext x; rw [m,even_mem]; rfl
    · right; ext x; rw [m,odd_mem]; rfl
    · left; ext x; rw [m,even_mem]; cases x with
      | r j | sr j => fin_cases j <;> decide
    · right; ext x; rw [m,odd_mem]; cases x with
      | r j | sr j => fin_cases j <;> decide

end CatLib.Dihedral