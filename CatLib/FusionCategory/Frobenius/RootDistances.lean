/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:45:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValueCuts
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Prescribing distances to a finite set of roots

Avoid cancellation on the sphere by solving a single polynomial equation.
The product of distances to the centers in the closed ball is prescribed
to be the corresponding power of the radius. Consequently all these
distances equal the radius. The other distances are automatic.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Finset Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)

theorem nearest {x a b : E} (h : v (x-a) ≤ v (x-b)) :
    v (x-b) = max (v (x-a)) (v (a-b)) := by
  apply le_antisymm
  · simpa only [sub_add_sub_cancel] using v.map_add (x-a) (a-b)
  · apply max_le h
    have he : a-b = (x-b) - (x-a) := by abel
    rw [he]
    exact (v.map_sub _ _).trans (max_le le_rfl h)

variable [IsAlgClosed E]

theorem sphere (a t : E) (ht : 0 < v t) (s : Finset E) :
    ∃ y : E, ∀ b ∈ s, v (y-b) = max (v t) (v (a-b)) := by
  let S := insert a (s.filter fun b => v (a-b) ≤ v t)
  have ha : a ∈ S := mem_insert_self ..
  have hs (b) (hb : b ∈ S) : v (a-b) ≤ v t := by
    rcases mem_insert.mp hb with rfl | h
    · simp
    · exact (mem_filter.mp h).2
  let P := ∏ b ∈ S, (X - C b)
  have hp : (P - C (t ^ S.card)).degree ≠ 0 := by
    intro he
    have h := natDegree_eq_of_degree_eq_some he
    rw [natDegree_sub_C, show P.natDegree = S.card from natDegree_finsetProd_X_sub_C_eq_card S id]
      at h
    exact (card_pos.mpr ⟨a, ha⟩).ne' h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hp
  have e : ∏ b ∈ S, v (y-b) = ∏ _ ∈ S, v t := by
    rw [← map_prod, prod_const, ← map_pow]
    congr 1
    simpa [IsRoot, P, eval_prod, sub_eq_zero] using hy
  have hya : v (y-a) ≤ v t := by
    by_contra! hn
    have h' (b) (hb : b ∈ S) : v t < v (y-b) := by
      rw [← sub_add_sub_cancel y a b, v.map_add_eq_of_lt_left ((hs b hb).trans_lt hn)]
      exact hn
    exact e.symm.not_lt (prod_lt_prod_of_nonempty₀ (fun _ _ => ht) h' ⟨a, ha⟩)
  have hle (b) (hb : b ∈ S) : v (y-b) ≤ v t := by
    rw [← sub_add_sub_cancel y a b]
    exact (v.map_add _ _).trans (max_le hya (hs b hb))
  have hn (b) (hb : b ∈ S) : 0 < v (y-b) := by
    apply lt_of_le_of_ne zero_le
    intro h0
    rw [prod_eq_zero hb h0.symm, prod_const] at e
    exact (pow_pos ht _).ne e
  refine ⟨y, fun b hb => ?_⟩
  by_cases h : v (a-b) ≤ v t
  · have hm : b ∈ S := mem_insert_of_mem (mem_filter.mpr ⟨hb, h⟩)
    rw [max_eq_left h]
    exact (hle b hm).eq_or_lt.resolve_right fun hh =>
      e.not_lt (prod_lt_prod₀ hn hle ⟨b, hm, hh⟩)
  · rw [max_eq_right (le_of_not_ge h), ← sub_add_sub_cancel y a b,
      v.map_add_eq_of_lt_right (hya.trans_lt (lt_of_not_ge h))]

end CatLib.Frobenius.ValuedDescent
