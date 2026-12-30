/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:34:44 +08:00
-/
module

public import Mathlib.Order.KrullDimension

/-! # Lifting strict chains from a given initial point

A strictly increasing map carrying each upper interval onto the corresponding
upper interval allows one to lift all finite strict chains with prescribed
initial point. The map need not be injective on incomparable elements.
-/

@[expose] public section
namespace StrictMono

variable {α β : Type*} [PartialOrder α] [Preorder β] {f : α → β}
    (hf : StrictMono f) (h : ∀ x, f '' Set.Ici x = Set.Ici (f x))

include hf h

/-- Lift a strict successor, preserving the chosen source. -/
theorem exists_gt_of_image_Ici (x : α) (y : β) (lt : f x < y) :
    ∃ z, x < z ∧ f z = y := by
  obtain ⟨z, hz, rfl⟩ := (show y ∈ f '' Set.Ici x by rw [h]; exact lt.le)
  exact ⟨z, lt_of_le_not_ge hz (fun hzx => lt.not_ge (hf.monotone hzx)), rfl⟩

/-- Lifting arbitrary strict steps preserves the remaining height. -/
theorem coheight_of_image_Ici (x : α) : Order.coheight (f x) = Order.coheight x :=
  (Order.coheight_eq_of_strictMono f hf (hf.exists_gt_of_image_Ici h) x).symm

/-- A strict chain of any finite length lifts in full starting at any chosen
preimage of its head. -/
theorem lift_series_of_image_Ici (x : α) (p : LTSeries β) (start : p.head = f x) :
    ∃ q : LTSeries α, q.head = x ∧ q.map f hf = p := by
  have toList (s : LTSeries α) : (s.map f hf).toList = s.toList.map f := by
    rw [RelSeries.toList, RelSeries.toList, List.map_ofFn]
    rfl
  induction p using RelSeries.inductionOn generalizing x with
  | singleton y =>
    exact ⟨.singleton _ x, rfl, by cases show y = f x from start; rfl⟩
  | cons p y hy ih =>
    change y = f x at start
    subst y
    obtain ⟨z, hz, hpos⟩ := hf.exists_gt_of_image_Ici h x p.head hy
    obtain ⟨q, rfl, rfl⟩ := ih z hpos.symm
    refine ⟨q.cons x hz, rfl, ?_⟩
    apply RelSeries.toList_injective
    simp only [toList, RelSeries.toList_cons, List.map_cons]

end StrictMono

/-- Every step of a longest chain starting at a given point is a cover. -/
theorem LTSeries.covBy_of_length_eq_coheight_head {α : Type*} [Preorder α]
    (p : LTSeries α) (h : p.length = Order.coheight p.head) (i : Fin p.length) :
    p i.castSucc ⋖ p i.succ := by
  refine ⟨p.step i, fun z hx hy => ?_⟩
  have e := Order.coheight_eq_index_of_length_eq_head_coheight h
  have le := (add_le_add_left (Order.coheight_add_one_le hy) 1).trans
    (Order.coheight_add_one_le hx)
  rw [e, e, Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc] at le
  norm_cast at le
  omega



namespace OrderIso

variable {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)

/-- Transport every term of a strict chain along an order isomorphism. -/
def seriesEquiv : LTSeries α ≃ LTSeries β where
  toFun p := p.map e e.strictMono
  invFun p := p.map e.symm e.symm.strictMono
  left_inv p := RelSeries.ext rfl (funext fun i => e.symm_apply_apply (p i))
  right_inv p := RelSeries.ext rfl (funext fun i => e.apply_symm_apply (p i))

@[simp] theorem seriesEquiv_length (p : LTSeries α) :
    (e.seriesEquiv p).length = p.length := rfl

@[simp] theorem seriesEquiv_apply (p : LTSeries α) (i : Fin (p.length + 1)) :
    e.seriesEquiv p i = e (p i) := rfl

end OrderIso
