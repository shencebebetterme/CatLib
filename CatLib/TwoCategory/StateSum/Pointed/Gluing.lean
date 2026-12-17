/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:10:42 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Relabel

/-! # Gluing and relative state sums for finite group gauge theory

Match the restrictions of ordinary colorings on every common edge.
The equivalence with colorings of the union gives a contraction
formula, counting each shared vertex once. Exterior insertions may
depend arbitrarily on the fixed edges of a bistellar move.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {V G : Type*} [Group G] {C D : Chain V}

def restrict (C : Chain V) (g : FieldData V G) : FieldData V G :=
  fun x y => if Edge C x y then g x y else 1

def restriction {g : FieldData V G} (h : Flat C g) : Ordinary C G := by
  refine ⟨⟨restrict C g,?_,?_⟩,?_⟩
  · intro c hc i j l
    simp [restrict, Edge.of_mem hc,h c hc i j l]
  · intro x y _ e
    exact ite_eq_right e
  · intro x
    by_cases t : Edge C x x
    · exact (ite_eq_left t).trans (h.loop t)
    · exact ite_eq_right t

/-- The matching condition includes all labels on the shared skeleton. -/
def Agree (g : Ordinary C G) (l : Ordinary D G) : Prop :=
  ∀ x y, Edge C x y → Edge D x y → g.val.val x y = l.val.val x y

abbrev Pairs (C D : Chain V) (G : Type*) [Group G] :=
  {p : Ordinary C G × Ordinary D G // Agree p.1 p.2}

def join (g : Ordinary C G) (l : Ordinary D G) : FieldData V G :=
  fun x y => if Edge C x y then g.val.val x y else l.val.val x y

theorem join_left (g : Ordinary C G) (l : Ordinary D G) (x y : V) (e : Edge C x y) :
    join g l x y = g.val.val x y := ite_eq_left e

theorem Agree.join_right {g : Ordinary C G} {l : Ordinary D G} (h : Agree g l)
    (x y : V) (e : Edge D x y) : join g l x y = l.val.val x y := by
  by_cases a : Edge C x y
  · exact (join_left _ _ _ _ a).trans (h x y a e)
  · exact ite_eq_right a

def sew (p : Pairs C D G) : Ordinary (C ++ D) G := by
  let a := p.val.1
  let b := p.val.2
  refine ⟨⟨join a b,?_,?_⟩,?_⟩
  · intro c hc i j l
    rcases List.mem_append.mp hc with e|e
    · have t (i j) := join_left a b _ _ (Edge.of_mem e i j)
      rw [t,t,t]
      exact a.val.property.flat c e i j l
    · have t (i j) := p.property.join_right _ _ (Edge.of_mem e i j)
      change join a b _ _ * join a b _ _ = join a b _ _
      rw [t,t,t]
      exact b.val.property.flat c e i j l
  · intro x y _ m
    rw [edge_append,not_or] at m
    rw [join, ite_eq_right m.1, b.absent m.2]
  · intro x
    change join a b x x = _
    simp [join, a.property, b.property]

def split (f : Ordinary (C ++ D) G) : Pairs C D G := by
  have h := (flat_append C D _).mp f.val.property.flat
  refine ⟨(restriction h.1,restriction h.2),?_⟩
  intro x y a b
  change restrict C _ _ _ = restrict D _ _ _
  simp [restrict,a,b]

/-- Restriction and gluing are inverse, including when the overlap
is disconnected or empty. -/
def sewing : Pairs C D G ≃ Ordinary (C ++ D) G where
  toFun := sew
  invFun := split
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Ordinary.ext
      intro x y e
      exact (ite_eq_left e).trans (join_left _ _ _ _ e)
    · apply Ordinary.ext
      intro x y e
      exact (ite_eq_left e).trans (p.property.join_right _ _ e)
  right_inv g := by
    apply Ordinary.ext
    intro x y e
    rcases (edge_append C D x y).mp e with t|t
    · exact (join_left _ _ _ _ t).trans (ite_eq_left t)
    · exact ((split g).property.join_right _ _ t).trans (ite_eq_left t)

variable {k : Type*} [Field k] [Fintype V] [Fintype G] (M : Model G kˣ)

/-- Contract the two open amplitudes, with a single normalization
for the union of their vertex sets. -/
theorem gluing [CharZero k] (C D : Chain V) :
    Z M (C ++ D) = ((Fintype.card G : k) ^ Fintype.card (Active (C ++ D)))⁻¹ *
      ∑ p : Pairs C D G, (amplitude M C p.val.1.val.val).val *
        (amplitude M D p.val.2.val.val).val := by
  rw [normalization]
  congr 1
  symm
  apply Fintype.sum_equiv sewing
  intro p
  change _ = (amplitude M (C ++ D) (join p.val.1 p.val.2)).val
  rw [amplitude_append,amplitude_congr M (join_left p.val.1 p.val.2),
    amplitude_congr M p.property.join_right,Units.val_mul]

/-- A state sum with a prescribed function of edge labels. This
includes projectors fixing the boundary and defect weights. -/
def insertion (C : Chain V) (F : FieldData V G → k) : k :=
  ((Fintype.card G : k) ^ Fintype.card V)⁻¹ *
    ∑ g : Color C G, F g.val * (amplitude M C g.val).val

theorem insertion_one (C : Chain V) : insertion M C (fun _ => 1) = Z M C := by
  simp [insertion,Z]

/-- Relative invariance under moves away from the support of an insertion. -/
theorem insertion_move {O : Chain V} {u : Fin 6 → V} (P Q : Patch O u)
    (s : Q.side = P.sideᶜ) (p : Q.pos = !P.pos)
    (F : FieldData V G → k) (h : ∀ f g, (∀ x y, Edge O x y → f x y = g x y) → F f = F g) :
    insertion M P.region F = insertion M Q.region F := by
  unfold insertion
  congr 1
  apply Fintype.sum_equiv (P.transport Q)
  intro g
  rw [Patch.transported M P Q s p g, h _ _ (P.unchanged Q g)]

end CatLib.TwoCategory.StateSum
