/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:26 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Stokes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Changing adjacent vertices in a global ordering

The tetrahedral correction inserts the first endpoint immediately
after the second. For each incident 4-simplex the six-term identity
on the resulting degenerate 5-simplex compares the two orderings.
This proof also tracks the boundary contribution for open chains.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Order
open Pointed.Pentagon
open scoped Classical
variable {G V A : Type*} [Group G] [CommGroup A]
    (M : Model G A) {C : Chain V} {c : Cell V} {g : FieldData V G}

def simplex (g : FieldData V G) (a b c d e : V) : A :=
  M.scalar (g a b) (g b c) (g c d) (g d e)

def eval (g : FieldData V G) (c : Cell V) (a b j d e : Fin 5) :=
  simplex M g (c.v a) (c.v b) (c.v j) (c.v d) (c.v e)

local notation "W" => eval M g c

theorem six (h : Flat C g) (hc : c ∈ C) (a b j d e f : Fin 5) :
    W b j d e f * W a b d e f * W a b j d f =
      W a j d e f * W a b j e f * W a b j d e := by
  have r := M.cocycle (g (c.v a) (c.v b)) (g (c.v b) (c.v j)) (g (c.v j) (c.v d))
    (g (c.v d) (c.v e)) (g (c.v e) (c.v f))
  rw [h c hc b j d,h c hc d e f,h c hc a b j,h c hc j d e] at r
  exact r

def correction (g : FieldData V G) (x y : V) (t : Tet V) :=
  if t 0 = x ∧ t 1 = y then simplex M g (t 0) (t 1) (t 0) (t 2) (t 3)
  else if t 1 = x ∧ t 2 = y then (simplex M g (t 0) (t 1) (t 2) (t 1) (t 3))⁻¹
  else if t 2 = x ∧ t 3 = y then simplex M g (t 0) (t 1) (t 2) (t 3) (t 2)
  else 1

def AtPair (x y : V) (c : Cell V) (i : Fin 4) : Prop :=
  ∀ j l : Fin 5, c.v j = x ∧ c.v l = y ↔ j = i.castSucc ∧ l = i.succ

def swap (i : Fin 4) (c : Cell V) : Cell V :=
  ⟨c.v ∘ Equiv.swap i.castSucc i.succ,!c.pos⟩

/-- On an incident cell the unsigned weights multiply to the
coboundary of the tetrahedral correction. -/
theorem compare (h : Flat C g) (hc : c ∈ C) {x y : V} {i : Fin 4} (a : AtPair x y c i) :
    differential (correction M g x y) c = W 0 1 2 3 4 * eval M g (swap i c) 0 1 2 3 4 := by
  have z (j) : g (c.v j) (c.v j) = 1 := h.loop (Edge.of_mem hc j j)
  have deg0 : W 0 0 2 3 4 = 1 := by rw [eval,simplex,z,M.normalized.one_left]
  have deg1 : W 0 1 1 3 4 = 1 := by rw [eval,simplex,z,M.normalized.one_second]
  have deg2 : W 0 1 2 2 4 = 1 := by rw [eval,simplex,z,M.normalized.one_third]
  have deg3 : W 0 1 2 3 3 = 1 := by rw [eval,simplex,z,M.normalized.one_right]
  unfold AtPair at a
  simp only [differential,correction,tetra,Function.comp_apply,a]
  fin_cases i
  · have e := six M h hc 0 1 0 2 3 4
    rw [deg0] at e
    change 1 * (W 0 1 0 3 4) * (W 0 1 0 2 3) / (1 * (W 0 1 0 2 4)) =
      W 0 1 2 3 4 * W 1 0 2 3 4
    apply Additive.ofMul.injective
    have z := congrArg Additive.ofMul e
    simp only [ofMul_one,ofMul_div,ofMul_mul] at z ⊢
    linear_combination (norm := abel) -z
  · have e := six M h hc 0 1 2 1 3 4
    rw [deg1] at e
    change (W 1 2 1 3 4) * 1 * (W 0 1 2 1 3)⁻¹ / (1 * (W 0 1 2 1 4)⁻¹) =
      W 0 1 2 3 4 * W 0 2 1 3 4
    apply Additive.ofMul.injective
    have z := congrArg Additive.ofMul e
    simp only [ofMul_one,ofMul_div,ofMul_mul,ofMul_inv] at z ⊢
    linear_combination (norm := abel) z
  · have e := six M h hc 0 1 2 3 2 4
    rw [deg2] at e
    change (W 1 2 3 2 4)⁻¹ * 1 * (W 0 1 2 3 2) / ((W 0 2 3 2 4)⁻¹ * 1) =
      W 0 1 2 3 4 * W 0 1 3 2 4
    apply Additive.ofMul.injective
    have z := congrArg Additive.ofMul e
    simp only [ofMul_one,ofMul_div,ofMul_mul,ofMul_inv] at z ⊢
    linear_combination (norm := abel) -z
  · have e := six M h hc 0 1 2 3 4 3
    rw [deg3] at e
    change (W 1 2 3 4 3) * (W 0 1 3 4 3) * 1 / ((W 0 2 3 4 3) * 1) =
      W 0 1 2 3 4 * W 0 1 2 4 3
    apply Additive.ofMul.injective
    have z := congrArg Additive.ofMul e
    simp only [ofMul_one,ofMul_div,ofMul_mul] at z ⊢
    linear_combination (norm := abel) z

/-- Every incident cell has the same adjacent pair. This permits
arbitrary cells away from the changed edge. -/
def Adjacent (C : Chain V) (x y : V) : Prop :=
  ∀ c ∈ C, (∃ i, AtPair x y c i) ∨ ∀ j l, ¬ (c.v j = x ∧ c.v l = y)

def reorder (x y : V) (c : Cell V) : Cell V :=
  if h : ∃ i, AtPair x y c i then swap h.choose c else c

theorem perm (x y : V) (c : Cell V) :
    ∃ e : Equiv.Perm (Fin 5), (reorder x y c).v = c.v ∘ e := by
  unfold reorder
  split
  · next h => exact ⟨Equiv.swap h.choose.castSucc h.choose.succ,rfl⟩
  · exact ⟨Equiv.refl _,rfl⟩

theorem edge_map (x y : V) (C : Chain V) (a b : V) :
    Edge (C.map (reorder x y)) a b ↔ Edge C a b := by
  constructor
  · rintro ⟨c,h,i,j,rfl,rfl⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,t⟩ := perm x y d
    rw [t]
    exact Edge.of_mem hd (e i) (e j)
  · rintro ⟨c,h,i,j,rfl,rfl⟩
    obtain ⟨e,t⟩ := perm x y c
    exact ⟨_,List.mem_map_of_mem h,e.symm i,e.symm j, by simp [t],by simp [t]⟩

theorem legal_map (x y : V) (C : Chain V) (g : FieldData V G) :
    Legal C g ↔ Legal (C.map (reorder x y)) g := by
  constructor
  · intro h
    refine ⟨?_,fun a b l m => h.outside a b l (mt (edge_map x y C _ _).mpr m)⟩
    intro c hc i j l
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨e,t⟩ := perm x y d
    rw [t]
    exact h.flat d hd (e i) (e j) (e l)
  · intro h
    refine ⟨?_,fun a b l m => h.outside a b l (mt (edge_map x y C _ _).mp m)⟩
    intro c hc i j l
    obtain ⟨e,t⟩ := perm x y c
    simpa only [t,Function.comp_apply,Equiv.apply_symm_apply] using
      h.flat (reorder x y c) (List.mem_map_of_mem hc) (e.symm i) (e.symm j) (e.symm l)

theorem swap_weight (h : Flat C g) {x y : V} (s : Adjacent C x y) (hc : c ∈ C) :
    weight M g c = weight M g (reorder x y c) *
      orient c.pos (differential (correction M g x y) c) := by
  unfold reorder
  split
  · next a =>
    rw [compare M h hc a.choose_spec]
    change orient c.pos (W 0 1 2 3 4) =
      orient (!c.pos) (eval M g (swap a.choose c) 0 1 2 3 4) * _
    rw [orient_not,orient_mul,mul_comm _ (_ * _),mul_inv_cancel_right]
  · next m =>
    have no := (s c hc).resolve_left m
    simp [differential,correction,tetra,no,orient]

theorem boundary_change (h : Flat C g) {x y : V} (s : Adjacent C x y) :
    amplitude M C g =
      amplitude M (C.map (reorder x y)) g * flux (correction M g x y) C := by
  unfold amplitude
  rw [List.map_map]
  exact stokes _ _ _ _ (fun _ hc => swap_weight M h s hc)

/-- Any adjacent transposition of a compatible vertex ordering
preserves the sum on a closed input. -/
theorem Z_reorder {k : Type*} [Field k] [Fintype V] [Fintype G]
    (N : Model G kˣ) {x y : V} (s : Adjacent C x y) (t : Closed C) :
    Z N C = Z N (C.map (reorder x y)) := by
  apply Z_eq_of_equiv N (Equiv.subtypeEquivRight (legal_map x y C))
  intro f
  rw [boundary_change N f.property.flat s,t.flux_one,mul_one]
  rfl

end CatLib.TwoCategory.StateSum.Order
