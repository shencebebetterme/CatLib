/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:56:28 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Fields

/-! # Four-balls in the boundary of the ordered 5-simplex

A side of a bistellar move is specified by any nonempty proper subset
of the six facets. Its faces have a common vertex. Restriction of a
flat field to that star recovers every edge of the side. We also prove
that a flat field on the full boundary is flat on any triple.
-/

@[expose] public section
namespace CatLib.TwoCategory.StateSum
open scoped Classical
variable {V G : Type*} [Group G]

def sign (p : Bool) (i : Fin 6) := if i.val % 2 = 0 then p else !p

def facet (u : Fin 6 → V) (p : Bool) (i : Fin 6) : Cell V :=
  ⟨u ∘ i.succAbove, sign p i⟩

/-- Facets carry their induced boundary orientations. -/
noncomputable def cluster (u : Fin 6 → V) (p : Bool) (S : Finset (Fin 6)) : Chain V :=
  S.toList.map (facet u p)

@[simp] theorem mem_cluster {u : Fin 6 → V} {p : Bool} {S : Finset (Fin 6)}
    {c : Cell V} : c ∈ cluster u p S ↔ ∃ i ∈ S, facet u p i = c := by simp [cluster]

variable {u : Fin 6 → V} {p : Bool} {S : Finset (Fin 6)}

theorem facet_mem {i : Fin 6} (h : i ∈ S) : facet u p i ∈ cluster u p S :=
  mem_cluster.mpr ⟨i,h,rfl⟩

/-- Triples of vertices in the six-vertex neighborhood. -/
def Inside (u : Fin 6 → V) (x : V) : Prop := ∃ i, u i = x

theorem edge_inside {x y : V} (h : Edge (cluster u p S) x y) : Inside u x ∧ Inside u y := by
  obtain ⟨c,hc,a,b,rfl,rfl⟩ := h
  obtain ⟨i,_,rfl⟩ := mem_cluster.mp hc
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem contains {i r : Fin 6} (h : r ≠ i) : ∃ j, (facet u p i).v j = u r := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq h
  exact ⟨j,congrArg u hj⟩

theorem root_mem {r : Fin 6} (hr : r ∉ S) {c : Cell V} (hc : c ∈ cluster u p S) :
    ∃ j, c.v j = u r := by
  obtain ⟨i,hi,rfl⟩ := mem_cluster.mp hc
  exact contains (by rintro rfl; contradiction)

theorem root_edge {r : Fin 6} (hr : r ∉ S) {x : V} (hx : Edge (cluster u p S) x x) :
    Edge (cluster u p S) (u r) x := by
  obtain ⟨c,hc,i,j,h,_⟩ := hx
  obtain ⟨t,ht⟩ := root_mem hr hc
  exact ⟨c,hc,t,i,ht,h⟩

theorem root_active {r : Fin 6} (hr : r ∉ S) (hs : S.Nonempty) :
    Edge (cluster u p S) (u r) (u r) := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨t,ht⟩ := root_mem (u := u) (p := p) hr (facet_mem hi)
  exact ⟨_,facet_mem hi,t,t,ht,ht⟩

theorem Flat.root {r : Fin 6} (hr : r ∉ S) {g : FieldData V G}
    (h : Flat (cluster u p S) g) {x y : V} (e : Edge (cluster u p S) x y) :
    g (u r) x * g x y = g (u r) y := by
  obtain ⟨c,hc,i,j,rfl,rfl⟩ := e
  obtain ⟨t,ht⟩ := root_mem hr hc
  rw [← ht]
  exact h c hc t i j

private theorem avoid (a b c : Fin 6) : ∃ i : Fin 6, a ≠ i ∧ b ≠ i ∧ c ≠ i := by
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
  · exact ⟨0,h⟩
  by_cases l : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1
  · exact ⟨1,l⟩
  by_cases m : a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2
  · exact ⟨2,m⟩
  exact ⟨3,by omega⟩

theorem edge_full {x y : V} (hx : Inside u x) (hy : Inside u y) :
    Edge (cluster u p Finset.univ) x y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨i,ha,hb,_⟩ := avoid a b b
  obtain ⟨j,hj⟩ := contains (u := u) (p := p) ha
  obtain ⟨l,hl⟩ := contains (u := u) (p := p) hb
  exact ⟨_,facet_mem (Finset.mem_univ i),j,l,hj,hl⟩

theorem Flat.triple {g : FieldData V G} (h : Flat (cluster u p Finset.univ) g)
    {x y z : V} (hx : Inside u x) (hy : Inside u y) (hz : Inside u z) :
    g x y * g y z = g x z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  obtain ⟨i,ha,hb,hc⟩ := avoid a b c
  obtain ⟨j,hj⟩ := contains (u := u) (p := p) ha
  obtain ⟨l,hl⟩ := contains (u := u) (p := p) hb
  obtain ⟨m,hm⟩ := contains (u := u) (p := p) hc
  rw [← hj,← hl,← hm]
  exact h _ (facet_mem (Finset.mem_univ i)) j l m

end CatLib.TwoCategory.StateSum
