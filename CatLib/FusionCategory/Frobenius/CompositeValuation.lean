/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:50:18 +08:00
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Refining a valuation by a valuation on its residue field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open IsLocalRing
open scoped Classical

variable {Ω : Type} [Field Ω]
variable (W : ValuationSubring Ω) (V : ValuationSubring (ResidueField W))

def refineAt : ValuationSubring Ω where
  carrier := {x | ∃ h : x ∈ W, residue W ⟨x,h⟩ ∈ V}
  zero_mem' := ⟨zero_mem W, by change residue W 0 ∈ V; rw [map_zero]; exact zero_mem V⟩
  one_mem' := ⟨one_mem W, by change residue W 1 ∈ V; rw [map_one]; exact one_mem V⟩
  add_mem' := by
    rintro x y ⟨hx,u⟩ ⟨hy,v⟩
    exact ⟨add_mem hx hy,(map_add (residue W) ⟨x,hx⟩ ⟨y,hy⟩).symm ▸ add_mem u v⟩
  neg_mem' := by
    rintro x ⟨hx,u⟩
    exact ⟨neg_mem hx,(map_neg (residue W) ⟨x,hx⟩).symm ▸ neg_mem u⟩
  mul_mem' := by
    rintro x y ⟨hx,u⟩ ⟨hy,v⟩
    exact ⟨mul_mem hx hy,(map_mul (residue W) ⟨x,hx⟩ ⟨y,hy⟩).symm ▸ mul_mem u v⟩
  mem_or_inv_mem' := by
    intro x
    have small (z : Ω) (hz : W.valuation z < 1) :
        ∃ h : z ∈ W, residue W ⟨z,h⟩ ∈ V := by
      refine ⟨(W.valuation_le_one_iff _).mp hz.le,?_⟩
      rw [show residue W _ = 0 from (residue_eq_zero_iff _).mpr
        ((W.valuation_lt_one_iff _).mpr hz)]
      exact zero_mem V
    by_cases a : W.valuation x < 1
    · exact Or.inl (small x a)
    by_cases b : W.valuation x⁻¹ < 1
    · exact Or.inr (small _ b)
    have n : x ≠ 0 := fun h => a (by rw [h,map_zero]; exact zero_lt_one)
    have s : x⁻¹ ∈ W := (W.valuation_le_one_iff _).mp (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt a))
    have m : x ∈ W := (W.valuation_le_one_iff _).mp (le_of_not_gt fun t =>
      b (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ t))
    rcases V.mem_or_inv_mem (residue W ⟨x,m⟩) with t | t
    · exact Or.inl ⟨m,t⟩
    have e : residue W ⟨x,m⟩ * residue W ⟨x⁻¹,s⟩ = 1 := by
      rw [← map_mul,show (⟨x,m⟩ : W) * ⟨x⁻¹,s⟩ = 1 from Subtype.ext (mul_inv_cancel₀ n),
        map_one]
    exact Or.inr ⟨s,(eq_inv_of_mul_eq_one_right e).symm ▸ t⟩

theorem finer : refineAt W V ≤ W := fun _ h => h.choose

theorem refineAt_mem (x : W) : x.val ∈ refineAt W V ↔ residue W x ∈ V :=
  ⟨fun ⟨_,h⟩ => h,fun t => ⟨x.property,t⟩⟩

theorem small_refineAt {x : Ω} (h : W.valuation x < 1) : x ∈ refineAt W V := by
  refine ⟨(W.valuation_le_one_iff _).mp h.le,?_⟩
  rw [show residue W _ = 0 from (residue_eq_zero_iff _).mpr
    ((W.valuation_lt_one_iff _).mpr h)]
  exact zero_mem V

end CatLib.Frobenius.ValuedDescent
