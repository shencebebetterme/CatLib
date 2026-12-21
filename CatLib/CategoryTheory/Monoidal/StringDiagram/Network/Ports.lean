/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:30:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Criteria

/-! # Ordered incidence lists on the two boundaries of a progressive diagram -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}
open Diagram Colors
variable {V W : Type}

inductive Ports (V : Type) : Boundary I → Type u
  | empty : Ports V .empty
  | wire {i : I} : V → Ports V (.wire i)
  | pair {x y : Boundary I} : Ports V x → Ports V y → Ports V (x ⋆ᵇ y)

namespace Ports

def map (f : V → W) : {a : Boundary I} → Ports V a → Ports W a
  | _, .empty => .empty
  | _, .wire v => .wire (f v)
  | _, .pair p q => .pair (map f p) (map f q)

def constant (v : V) : (a : Boundary I) → Ports V a
  | .empty => .empty
  | .wire _ => .wire v
  | .pair x y => .pair (constant v x) (constant v y)

def read (f : V → Bool) : {a : Boundary I} → Ports V a → (a.obj (palette I)).carrier
  | .empty, .empty => ()
  | .wire _, .wire v => f v
  | .pair _ _, .pair p q => (read f p,read f q)

@[simp] theorem read_map (f : V → W) (p : Ports V a) (g : W → Bool) :
    (p.map f).read g = p.read (g ∘ f) := by
  induction p with
  | pair _ _ h k => exact Prod.ext h k
  | _ => rfl

theorem read_constant (v : V) (f : V → Bool) (a : Boundary I) :
    (constant v a).read f = mono blank a (f v) := by
  induction a with
  | pair _ _ h k => exact Prod.ext h k
  | _ => rfl

def edges : {a : Boundary I} → Ports V a → Ports V a → List (V × V)
  | _, .empty, .empty => []
  | _, .wire x, .wire y => [(x,y)]
  | _, .pair p q, .pair r s => edges p r ++ edges q s

@[simp] theorem length_edges (p q : Ports V a) : (p.edges q).length = a.width := by
  induction p with
  | pair _ _ h k => cases q; simp [edges,width,h,k]
  | _ => cases q; rfl

end Ports

def Respects (f : V → Bool) (e : List (V × V)) := ∀ i ∈ e, f i.1 = f i.2

@[simp] theorem respects_append (f : V → Bool) (e t : List (V × V)) :
    Respects f (e ++ t) ↔ Respects f e ∧ Respects f t := by
  simp [Respects,or_imp,forall_and]

@[simp] theorem respects_map (f : W → Bool) (e : List (V × V)) (g : V → W) :
    Respects f (e.map (Prod.map g g)) ↔ Respects (f ∘ g) e := by
  simp [Respects]
  grind

@[simp] theorem respects_edges (f : V → Bool) (p q : Ports V a) :
    Respects f (p.edges q) ↔ p.read f = q.read f := by
  induction p with
  | empty => cases q; simp [Respects,Ports.edges]
  | wire => cases q; simp [Respects,Ports.edges,Ports.read]
  | pair _ _ h k =>
    cases q
    rw [Ports.edges,respects_append,h,k]
    exact ⟨fun t => Prod.ext t.1 t.2,fun t => ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩⟩

end CatLib.StringDiagram
