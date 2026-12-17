/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:55:21 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Fields and oriented four-simplex amplitudes

Douglas–Reutter §§3.3–3.4 specialized to the finite ordinary group case.
The 1-cell on a triangle exists exactly at a flat triple. Each tetrahedron
then has its distinguished scalar basis, so the two orientations evaluate
opposite pentagon modifications. Every used vertex costs a factor of
`|G|⁻¹`. For convenient local moves we allow a fixed pool of unused
vertices, each with one freely summed diagonal coordinate. See
`normalization` for the comparison with the usual active-vertex sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon CategoryTheory
open scoped Classical
universe u v w
variable {V : Type u} {G : Type v} [Group G] {A : Type w} [CommGroup A]

/-- An ordered four-simplex with an orientation relative to its ordering. -/
structure Cell (V : Type*) where
  v : Fin 5 → V
  pos : Bool

abbrev Chain (V : Type*) := List (Cell V)
abbrev FieldData (V G : Type*) := V → V → G

def Edge (C : Chain V) (x y : V) : Prop :=
  ∃ c ∈ C, ∃ i j, c.v i = x ∧ c.v j = y

theorem Edge.of_mem {C : Chain V} {c : Cell V} (h : c ∈ C) (i j : Fin 5) :
    Edge C (c.v i) (c.v j) := ⟨c,h,i,j,rfl,rfl⟩

theorem Edge.left {C : Chain V} {x y : V} (h : Edge C x y) : Edge C x x := by
  obtain ⟨c,h,i,j,rfl,rfl⟩ := h
  exact .of_mem h i i

theorem Edge.symm {C : Chain V} {x y : V} (h : Edge C x y) : Edge C y x := by
  obtain ⟨c,h,i,j,rfl,rfl⟩ := h
  exact .of_mem h j i

@[simp] theorem edge_append (C D : Chain V) (x y : V) :
    Edge (C ++ D) x y ↔ Edge C x y ∨ Edge D x y := by
  simp only [Edge,List.mem_append]
  grind

/-- Flatness uses all orders of each triple. On active edges this
includes the identities and inverse labels. -/
def Flat (C : Chain V) (g : FieldData V G) : Prop :=
  ∀ c ∈ C, ∀ i j l, g (c.v i) (c.v j) * g (c.v j) (c.v l) = g (c.v i) (c.v l)

@[simp] theorem flat_append (C D : Chain V) (g : FieldData V G) :
    Flat (C ++ D) g ↔ Flat C g ∧ Flat D g := by
  simp only [Flat,List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc),fun d hd => h d (.inr hd)⟩,
    fun ⟨h,l⟩ c hc => hc.elim (h c) (l c)⟩

theorem Flat.loop {C : Chain V} {g : FieldData V G} (h : Flat C g)
    {x : V} (hx : Edge C x x) : g x x = 1 := by
  obtain ⟨c,hc,i,j,rfl,_⟩ := hx
  exact mul_left_cancel ((h c hc i i i).trans (mul_one _).symm)

/-- A coloring chooses a 1-morphism for each oriented triangle. -/
def triangle {C : Chain V} {g : FieldData V G} (h : Flat C g)
    {c : Cell V} (hc : c ∈ C) (i j l : Fin 5) :
    (⟨g (c.v i) (c.v j) * g (c.v j) (c.v l)⟩ : Vertex G A) ⟶
      ⟨g (c.v i) (c.v l)⟩ :=
  ⟨h c hc i j l⟩

/-- Unused off-diagonal slots have no summation multiplicity. -/
structure Legal (C : Chain V) (g : FieldData V G) : Prop where
  flat : Flat C g
  outside : ∀ x y, x ≠ y → ¬ Edge C x y → g x y = 1

abbrev Color (C : Chain V) (G : Type*) [Group G] := {g : FieldData V G // Legal C g}

def orient (p : Bool) (a : A) : A := if p then a else a⁻¹

@[simp] theorem orient_not (p : Bool) (a : A) : orient (!p) a = (orient p a)⁻¹ := by
  cases p <;> simp [orient]

theorem orient_mul (p : Bool) (a b : A) :
    orient p (a*b) = orient p a * orient p b := by
  cases p <;> simp [orient, mul_comm]

/-- Pointed 10j weight at the unit tetrahedral basis vectors. -/
def weight (M : Model G A) (g : FieldData V G) (c : Cell V) : A :=
  orient c.pos (M.scalar (g (c.v 0) (c.v 1)) (g (c.v 1) (c.v 2))
    (g (c.v 2) (c.v 3)) (g (c.v 3) (c.v 4)))

/-- Product over the oriented four-simplices, with multiplicities. -/
def amplitude (M : Model G A) (C : Chain V) (g : FieldData V G) : A :=
  (C.map (weight M g)).prod

@[simp] theorem amplitude_append (M : Model G A) (C D : Chain V) (g : FieldData V G) :
    amplitude M (C ++ D) g = amplitude M C g * amplitude M D g := by
  simp [amplitude]

theorem amplitude_congr (M : Model G A) {C : Chain V} {g l : FieldData V G}
    (h : ∀ x y, Edge C x y → g x y = l x y) :
    amplitude M C g = amplitude M C l := by
  refine congrArg List.prod (List.map_congr_left ?_)
  intro c hc
  unfold weight
  rw [h _ _ (.of_mem hc 0 1), h _ _ (.of_mem hc 1 2), h _ _ (.of_mem hc 2 3),
    h _ _ (.of_mem hc 3 4)]

variable [Fintype V] [Fintype G] {k : Type w} [Field k]

/-- Normalized four-dimensional state sum for a scalar pointed model. -/
def Z (M : Model G kˣ) (C : Chain V) : k :=
  ((Fintype.card G : k) ^ Fintype.card V)⁻¹ *
    ∑ g : Color C G, (amplitude M C g.val).val

theorem Z_eq_of_equiv (M : Model G kˣ) {C D : Chain V} (e : Color C G ≃ Color D G)
    (h : ∀ g, amplitude M C g.val = amplitude M D (e g).val) : Z M C = Z M D := by
  unfold Z
  congr 1
  exact Fintype.sum_equiv e _ _ fun g => congrArg Units.val (h g)

end CatLib.TwoCategory.StateSum
