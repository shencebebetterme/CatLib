/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:02 +08:00
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

/-! # Local edge factors in Douglas–Reutter, Lemma 4.1.5

The product on each ordered simplex uses consecutive edges and the
edge from first to last. Rewriting these products in terms of subfaces
allows the global product to be grouped by links. We check the edge
multiplicities in the standard simplex as a multiset equality, then
transport it along the ordered vertex map and apply the edge labels.
-/

@[expose] public section
namespace CatLib.TwoCategory.StateSum
open Finset

variable {V : Type*} [LinearOrder V] {A : Type*} [CommGroup A]

/-- The edge from the first vertex of a simplex to the last. -/
def longEdge (s : Finset V) : Finset V :=
  if h : s.Nonempty then {s.min' h, s.max' h} else ∅

/-- Increasing relabellings preserve the long edge. -/
theorem longEdge_image {U : Type*} [LinearOrder U] (v : U → V) (h : StrictMono v)
    (s : Finset U) :
    longEdge (s.image v) = (longEdge s).image v := by
  by_cases hs : s.Nonempty
  · rw [longEdge, dite_eq_left (hs.image v), longEdge, dite_eq_left hs, min'_image h.monotone,
      max'_image h.monotone, image_insert, image_singleton]
  · simp [not_nonempty_iff_eq_empty.mp hs, longEdge]

variable {n : ℕ} (w : Finset V → A) (v : Fin n → V) (h : StrictMono v)

private def weight (t : Multiset (Finset (Fin n))) : A :=
  (t.map fun e => w (e.image v)).prod

private theorem weight_add (s t : Multiset (Finset (Fin n))) :
    weight w v (s + t) = weight w v s * weight w v t := by
  rw [weight, Multiset.map_add, Multiset.prod_add]
  rfl

include h

private theorem liftProd (k : ℕ) :
    (∏ t ∈ (univ.image v).powersetCard k, w t) =
      weight w v ((univ : Finset (Fin n)).powersetCard k).val := by
  let e : Fin n ↪ V := ⟨v, h.injective⟩
  change (∏ t ∈ (univ.image e).powersetCard k, w t) = _
  rw [← map_eq_image, powersetCard_map, prod_map, prod_eq_multiset_prod]
  have he (s : Finset (Fin n)) : (mapEmbedding e).toEmbedding s = s.image v :=
    map_eq_image e s
  simp only [weight, he]

private theorem liftLongProd (k : ℕ) :
    (∏ t ∈ (univ.image v).powersetCard k, w (longEdge t)) =
      weight w v (((univ : Finset (Fin n)).powersetCard k).val.map longEdge) := by
  rw [liftProd (fun t => w (longEdge t)) v h]
  simp only [weight, Multiset.map_map, Function.comp_def, longEdge_image v h]

omit h

/-- The three boundary factors of a triangle account for all its edges. -/
theorem triangle_factors (v : Fin 3 → V) (hv : StrictMono v) :
    w {v 0, v 1} * w {v 1, v 2} * w {v 0, v 2} =
      ∏ e ∈ (univ.image v).powersetCard 2, w e := by
  have E : (univ.powersetCard 2 : Finset (Finset (Fin 3))).val =
      {{0,1}, {1,2}, {0,2}} := by decide
  rw [liftProd w v hv, E]
  simp [weight, mul_assoc]

/-- Tetrahedron rearrangement. The extreme edge belongs to two triangles
as their long edge, so the correction contributes its square. -/
theorem tetrahedron_factors (v : Fin 4 → V) (hv : StrictMono v) :
    w {v 0, v 1} * w {v 1, v 2} * w {v 2, v 3} * w {v 0, v 3} =
      (∏ e ∈ (univ.image v).powersetCard 2, w e) *
      (∏ t ∈ (univ.image v).powersetCard 3, w (longEdge t))⁻¹ *
      w (longEdge (univ.image v)) ^ 2 := by
  have E : ({{0,1}, {1,2}, {2,3}, {0,3}} : Multiset (Finset (Fin 4))) +
      (univ.powersetCard 3).val.map longEdge =
      (univ.powersetCard 2).val + {{0,3}, {0,3}} := by decide
  have eq := congrArg (weight w v) E
  rw [weight_add, weight_add] at eq
  rw [liftProd w v hv, liftLongProd w v hv, ← div_eq_mul_inv, div_mul_eq_mul_div,
    eq_div_iff_mul_eq', longEdge_image v hv, show longEdge (univ : Finset (Fin 4)) = {0,3} by decide]
  simpa [weight, mul_assoc, sq] using eq

/-- 4-simplex rearrangement. The long edges of its tetrahedral faces
replace the square correction in the tetrahedron formula. -/
theorem pentachoron_factors (v : Fin 5 → V) (hv : StrictMono v) :
    w {v 0, v 1} * w {v 1, v 2} * w {v 2, v 3} * w {v 3, v 4} * w {v 0, v 4} =
      (∏ e ∈ (univ.image v).powersetCard 2, w e) *
      (∏ t ∈ (univ.image v).powersetCard 3, w (longEdge t))⁻¹ *
      (∏ q ∈ (univ.image v).powersetCard 4, w (longEdge q)) := by
  have E : ({{0,1}, {1,2}, {2,3}, {3,4}, {0,4}} : Multiset (Finset (Fin 5))) +
      (univ.powersetCard 3).val.map longEdge =
      (univ.powersetCard 2).val + (univ.powersetCard 4).val.map longEdge := by decide
  have eq := congrArg (weight w v) E
  rw [weight_add, weight_add] at eq
  rw [liftProd w v hv, liftLongProd w v hv, liftLongProd w v hv, ← div_eq_mul_inv,
    div_mul_eq_mul_div, eq_div_iff_mul_eq']
  simpa [weight, mul_assoc] using eq

end CatLib.TwoCategory.StateSum
