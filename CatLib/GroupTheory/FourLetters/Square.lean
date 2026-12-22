/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:00:54 +08:00
-/
module

public import CatLib.GroupTheory.FourLetters.Support
public import CatLib.GroupTheory.OrderEight.Presentation

/-! # The square subgroup of the symmetric group on four letters -/

@[expose] public section
noncomputable section
namespace CatLib.FourLetters
open Equiv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open DihedralGroup

def R : S := swap 0 3 * swap 0 2 * swap 0 1

def square : DihedralGroup 4 →* S :=
  InversionPair.dihedral (u := R) (x := X) (by decide) (by decide) (by decide)

theorem inj : Function.Injective square := by
  apply (injective_iff_map_eq_one _).mpr
  rintro (i|i) <;> fin_cases i <;> decide

def L := square.range
def iso : DihedralGroup 4 ≃* L := MonoidHom.ofInjective inj
def a : L := iso (sr 0)
def b : L := iso (r 2)
theorem val_a : a.val = X := by change square (sr 0) = X; decide
theorem val_b : b.val = Y := by change square (r 2) = Y; decide

theorem index : L.index = 3 := by
  have t := L.card_mul_index
  rw [← Nat.card_congr iso.toEquiv,DihedralGroup.nat_card,cardS] at t
  omega

theorem sub : V ≤ L := by
  have u : X ∈ L := val_a ▸ a.property
  have v : Y ∈ L := val_b ▸ b.property
  intro g h
  rcases (mem _).mp h with rfl|rfl|rfl|rfl
  · exact L.one_mem
  · exact u
  · exact v
  · exact L.mul_mem u v

theorem conj_in {x : S} (h : x ∈ V) (g : S) : g⁻¹*x*g ∈ V := by
  simpa only [inv_inv] using (inferInstance : V.Normal).conj_mem x h g⁻¹

theorem basis {x : S} (h : x ∈ V) (ne : x ≠ 1) (g : S) :
    (⟨_,sub (conj_in h g)⟩ : L) = a ∨ (⟨_,sub (conj_in h g)⟩ : L) = b ∨
    (⟨_,sub (conj_in h g)⟩ : L) = a*b := by
  simp only [Subtype.ext_iff,Subgroup.coe_mul,val_a,val_b]
  refine ((mem _).mp (conj_in h g)).resolve_left fun e => ne ?_
  exact (MulAut.conj g⁻¹).injective (by rw [map_one,MulAut.conj_apply,inv_inv,e])

end CatLib.FourLetters