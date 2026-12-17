/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:08:22 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Normalization
public import CatLib.TwoCategory.StateSum.Pointed.Order

/-! # Invariance under changes of the vertex pool

An embedding of vertex names may introduce arbitrarily many unused
vertices. This lets one compare ordered complexes with different vertex
types, using a larger pool for intermediary bistellar moves.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {V W G : Type*} [Group G]

theorem Ordinary.absent {C : Chain V} (g : Ordinary C G) {x y : V} (e : ¬ Edge C x y) :
    g.val.val x y = 1 := by
  by_cases ne : x = y
  · subst y
    exact g.property _
  exact g.val.property.outside _ _ ne e

theorem Ordinary.ext {C : Chain V} {g h : Ordinary C G}
    (e : ∀ x y, Edge C x y → g.val.val x y = h.val.val x y) : g = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x y
  by_cases l : Edge C x y
  · exact e x y l
  exact (g.absent l).trans (h.absent l).symm

variable (i : V ↪ W) (C : Chain V)

def rename (c : Cell V) : Cell W := ⟨i ∘ c.v,c.pos⟩

theorem edge_rename (x y : V) :
    Edge (C.map (rename i)) (i x) (i y) ↔ Edge C x y := by
  constructor
  · rintro ⟨c,h,a,b,e,d⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨t,ht,a,b,i.injective e,i.injective d⟩
  · rintro ⟨c,h,a,b,rfl,rfl⟩
    exact ⟨_,List.mem_map_of_mem h,a,b,rfl,rfl⟩

def activeRename : Active C ≃ Active (C.map (rename i)) := by
  let f : Active C → Active (C.map (rename i)) :=
    fun x => ⟨i x,(edge_rename i C _ _).mpr x.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (i.injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨x,c,h,a,b,e,_⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨t.v a,Edge.of_mem ht a a⟩,Subtype.ext e⟩

def spread (g : FieldData V G) (x y : W) : G :=
  if hx : x ∈ Set.range i then
    if hy : y ∈ Set.range i then g hx.choose hy.choose else 1
  else 1

theorem spread_apply (g : FieldData V G) (x y : V) : spread i g (i x) (i y) = g x y := by
  have h (x) : i x ∈ Set.range i := ⟨x,rfl⟩
  have e (x) : (h x).choose = x := i.injective (h x).choose_spec
  unfold spread
  split
  · next hx =>
    split
    · next hy => rw [show hx.choose = x from e x, show hy.choose = y from e y]
    · next hy => exact (hy (h y)).elim
  · next hx => exact (hx (h x)).elim

def extend (g : Ordinary C G) : Ordinary (C.map (rename i)) G := by
  refine ⟨⟨spread i g.val.val,?_,?_⟩,?_⟩
  · intro c hc a b d
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    simp only [rename,Function.comp_apply,spread_apply]
    exact g.val.property.flat _ ht a b d
  · intro x y _ he
    unfold spread
    split
    · next hx =>
      split
      · next hy =>
        apply g.absent
        intro l
        have e := (edge_rename i C _ _).mpr l
        rw [hx.choose_spec,hy.choose_spec] at e
        exact he e
      · rfl
    · rfl
  · intro x
    change spread i g.val.val x x = _
    by_cases h : x ∈ Set.range i
    · obtain ⟨x,rfl⟩ := h
      rw [spread_apply,g.property]
    · simp [spread,h]

def pull (g : Ordinary (C.map (rename i)) G) : Ordinary C G :=
  ⟨⟨fun x y => g.val.val (i x) (i y),
    fun _ hc a b d => g.val.property.flat _ (List.mem_map_of_mem hc) a b d,
    fun x y _ m => g.absent (mt (edge_rename i C x y).mp m)⟩,fun _ => g.property _⟩

def renameFields : Ordinary C G ≃ Ordinary (C.map (rename i)) G where
  toFun := extend i C
  invFun := pull i C
  left_inv g := Ordinary.ext fun x y _ => spread_apply i g.val.val x y
  right_inv g := by
    apply Ordinary.ext
    rintro x y ⟨c,h,a,b,rfl,rfl⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact spread_apply i (pull i C g).val.val (t.v a) (t.v b)

variable {k : Type*} [Field k] [CharZero k] [Fintype V] [Fintype W] [Fintype G]

theorem Z_rename (M : Model G kˣ) :
    Z M C = Z M (C.map (rename i)) := by
  rw [normalization,normalization]
  have v : Fintype.card (Active C) = Fintype.card (Active (C.map (rename i))) :=
    Fintype.card_congr (activeRename i C)
  rw [v]
  congr 1
  apply Fintype.sum_equiv (renameFields i C)
  intro g
  apply congrArg Units.val
  unfold amplitude
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro c _
  change weight M g.val.val c = weight M (spread i g.val.val) (rename i c)
  simp only [weight,rename,Function.comp_apply,spread_apply]

end CatLib.TwoCategory.StateSum
