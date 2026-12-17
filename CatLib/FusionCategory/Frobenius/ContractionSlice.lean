/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:41:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionSlots

/-! # Summing out one edge with all other edge labels fixed -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {E : Type} [DecidableEq E] {D : E → Type} [∀ e, Fintype (D e)]
    {k : Type} [Field k]
variable [Fintype E]

def slice (s : Finset E) (x : Labels D) : Finset (Labels D) :=
  Finset.univ.filter fun y => ∀ e ∉ s, y e = x e

theorem mem_slice {s : Finset E} {x y : Labels D} :
    y ∈ slice s x ↔ ∀ e ∉ s, y e = x e := by simp [slice]

theorem slice_empty (x : Labels D) : slice ∅ x = {x} := by
  ext y
  simp [mem_slice,funext_iff]

theorem slice_univ (x : Labels D) : slice Finset.univ x = Finset.univ := by
  ext y
  simp [mem_slice]

theorem sum_edge {s : Finset E} {e : E} (he : e ∈ s) (x : Labels D) (F : Labels D → k) :
    ∑ y ∈ slice s x, F y =
      ∑ y ∈ slice (s.erase e) x, ∑ i, F (update y e i) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun y _ => (update y e (x e), y e))
    (fun t _ => update t.1 e t.2) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_product.mpr ⟨mem_slice.mpr ?_,Finset.mem_univ _⟩
    intro i hi
    by_cases h : i = e
    · subst i; simp
    · change update y e (x e) i = _
      rw [update_of_ne h]
      exact mem_slice.mp hy i (fun hm => hi (Finset.mem_erase.mpr ⟨h,hm⟩))
  · intro t ht
    apply mem_slice.mpr
    intro i hi
    have h : i ≠ e := fun eq => hi (eq.symm ▸ he)
    rw [update_of_ne h]
    exact mem_slice.mp (Finset.mem_product.mp ht).1 i
      (fun hm => hi (Finset.mem_of_mem_erase hm))
  · intro y _
    simp
  · rintro ⟨y,i⟩ h
    have hy : y e = x e := mem_slice.mp (Finset.mem_product.mp h).1 e (by simp)
    simp [← hy]
  · intro y _
    simp

end CatLib.Frobenius.Contraction
