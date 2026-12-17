/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:32 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Cluster

/-! # The coloring bijection across a four-dimensional bistellar move

Work relative to an arbitrary exterior. Its common edges with the six
vertices must be present on the chosen side. A side of size two misses
one edge whose label flatness determines. A side of size one also
misses a vertex. Its free diagonal coordinate records the new edge
from a common root. The construction works for every subset of facets
and both ambient orientations at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open scoped Classical
variable {V G : Type*} [Group G] {u : Fin 6 → V} {O : Chain V}

/-- Gluing condition on the exterior one-skeleton. -/
def Fits (O : Chain V) (u : Fin 6 → V) (C : Chain V) : Prop :=
  ∀ x y, Edge O x y → Inside u x → Inside u y → Edge C x y

/-- A single side of a bistellar move and a vertex common to its facets. -/
structure Patch (O : Chain V) (u : Fin 6 → V) where
  side : Finset (Fin 6)
  pos : Bool
  root : Fin 6
  used : side.Nonempty
  common : root ∉ side
  meets : Fits O u (cluster u pos side)

def fullBoundary (O : Chain V) (u : Fin 6 → V) :=
  O ++ cluster u true Finset.univ

namespace Patch
variable (P : Patch O u)

abbrev ball := cluster u P.pos P.side
abbrev region := O ++ P.ball

theorem old {x y : V} (h : Edge P.region x y) (hx : Inside u x) (hy : Inside u y) :
    Edge P.ball x y :=
  ((edge_append _ _ _ _).mp h).elim (fun e => P.meets _ _ e hx hy) id

/-- Transport from a common root. An inactive vertex contributes
its diagonal register, which will become a new edge label. -/
def potential (g : FieldData V G) (x : V) : G :=
  if Edge P.ball x x then g (u P.root) x else g x x

def fill (g : FieldData V G) : FieldData V G :=
  fun x y => if Inside u x ∧ Inside u y then (P.potential g x)⁻¹ * P.potential g y else g x y

theorem fixed {g : FieldData V G} (h : Legal P.region g) (x y : V) (e : Edge P.region x y) :
    P.fill g x y = g x y := by
  unfold fill
  split
  · next hx =>
    have t := P.old e hx.1 hx.2
    simp only [potential,ite_eq_left t.left,ite_eq_left t.symm.left]
    exact (inv_mul_eq_iff_eq_mul.mpr (((flat_append _ _ _).mp h.flat).2.root P.common t).symm)
  · rfl

theorem fill_legal {g : FieldData V G} (h : Legal P.region g) :
    Legal (fullBoundary O u) (P.fill g) := by
  constructor
  · apply (flat_append _ _ _).mpr
    constructor
    · intro c hc i j l
      have E (i j) := P.fixed h _ _ (Edge.of_mem (List.mem_append_left _ hc) i j)
      rw [E, E, E]
      exact h.flat c (List.mem_append_left _ hc) i j l
    · intro c hc i j l
      have v (i) := (edge_inside (Edge.of_mem hc i i)).1
      simp only [fill, ite_eq_left (And.intro (v _) (v _)), mul_inv_cancel_left, mul_assoc]
  · intro x y ne miss
    have a : ¬ (Inside u x ∧ Inside u y) :=
      fun e => miss ((edge_append _ _ _ _).mpr (.inr (edge_full e.1 e.2)))
    rw [fill, ite_eq_right a]
    apply h.outside x y ne
    intro e
    exact ((edge_append _ _ _ _).mp e).elim
      (fun t => miss ((edge_append _ _ _ _).mpr (.inl t))) (fun t => a (edge_inside t))

/-- Forget new entries, retaining a root transport when removing a vertex. -/
def cut (g : FieldData V G) : FieldData V G :=
  fun x y => if Edge P.region x y then g x y
    else if x = y then (if Inside u x then g (u P.root) x else g x x) else 1

theorem cut_edge (g : FieldData V G) {x y : V} (e : Edge P.region x y) :
    P.cut g x y = g x y := ite_eq_left e

theorem cut_legal {g : FieldData V G} (h : Legal (fullBoundary O u) g) :
    Legal P.region (P.cut g) := by
  constructor
  · intro c hc i j l
    rw [P.cut_edge _ (Edge.of_mem hc i j),P.cut_edge _ (Edge.of_mem hc j l),
      P.cut_edge _ (Edge.of_mem hc i l)]
    rcases List.mem_append.mp hc with e|e
    · exact h.flat c (List.mem_append_left _ e) i j l
    · have v (i) := (edge_inside (Edge.of_mem e i i)).1
      exact ((flat_append _ _ _).mp h.flat).2.triple (v i) (v j) (v l)
  · intro x y ne miss
    rw [cut, ite_eq_right miss, ite_eq_right ne]

theorem root_value {g : FieldData V G} (h : Legal P.region g) :
    P.potential g (u P.root) = 1 := by
  have v : Edge P.ball (u P.root) (u P.root) := root_active P.common P.used
  rw [potential, ite_eq_left v]
  exact h.flat.loop ((edge_append _ _ _ _).mpr (.inr v))

theorem cut_fill {g : FieldData V G} (h : Legal P.region g) : P.cut (P.fill g) = g := by
  funext x y
  by_cases e : Edge P.region x y
  · exact (P.cut_edge _ e).trans (P.fixed h x y e)
  rw [cut,ite_eq_right e]
  by_cases ne : x = y
  · subst y
    rw [ite_eq_left rfl]
    by_cases a : Inside u x
    · have b : ¬ Edge P.ball x x := fun t => e ((edge_append _ _ _ _).mpr (.inr t))
      rw [ite_eq_left a,fill,ite_eq_left (And.intro (show Inside u (u P.root) from ⟨_,rfl⟩) a),
        P.root_value h,inv_one,one_mul,potential,ite_eq_right b]
    · rw [ite_eq_right a,fill,ite_eq_right (fun t => a t.1)]
  · rw [ite_eq_right ne,h.outside _ _ ne e]

theorem potential_cut (g : FieldData V G) {x : V} (a : Inside u x) :
    P.potential (P.cut g) x = g (u P.root) x := by
  unfold potential
  split
  · next hx =>
    exact P.cut_edge _ ((edge_append _ _ _ _).mpr (.inr (root_edge P.common hx)))
  · next hx =>
    have m : ¬ Edge P.region x x := fun e => hx (P.old e a a)
    rw [cut,ite_eq_right m,ite_eq_left rfl,ite_eq_left a]

theorem fill_cut {g : FieldData V G} (h : Legal (fullBoundary O u) g) : P.fill (P.cut g) = g := by
  funext x y
  unfold fill
  split
  · next e =>
    rw [P.potential_cut g e.1,P.potential_cut g e.2]
    exact inv_mul_eq_iff_eq_mul.mpr (((flat_append _ _ _).mp h.flat).2.triple
      (show Inside u (u P.root) from ⟨_,rfl⟩) e.1 e.2).symm
  · next e =>
    by_cases he : Edge P.region x y
    · exact P.cut_edge _ he
    rw [cut,ite_eq_right he]
    by_cases eq : x = y
    · subst y
      rw [ite_eq_left rfl,ite_eq_right (fun a => e ⟨a,a⟩)]
    · rw [ite_eq_right eq]
      symm
      apply h.outside x y eq
      intro t
      exact ((edge_append _ _ _ _).mp t).elim
        (fun l => he ((edge_append _ _ _ _).mpr (.inl l))) (fun l => e (edge_inside l))

/-- A genuine bijection, including all free summation variables. -/
def expand : Color P.region G ≃ Color (fullBoundary O u) G where
  toFun g := ⟨_,P.fill_legal g.property⟩
  invFun g := ⟨_,P.cut_legal g.property⟩
  left_inv g := Subtype.ext (P.cut_fill g.property)
  right_inv g := Subtype.ext (P.fill_cut g.property)

end Patch
end CatLib.TwoCategory.StateSum
