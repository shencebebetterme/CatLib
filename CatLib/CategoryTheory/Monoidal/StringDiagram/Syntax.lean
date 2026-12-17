/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:58:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Insertion
public import CatLib.CategoryTheory.Monoidal.StringDiagram.Rebracket

/-! # Progressive planar diagrams in tensor expression syntax

Wires are typed by I. A frame inserts identities on either side.
The last two constructors allow the two orders of partial overlap.
Composition is the special case of insertion into the empty frame.
Each occurrence of a node gets an independent label.
-/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v w v' w'
variable {I : Type u} {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {D : Type v'} [Category.{w'} D] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
open Boundary

inductive Diagram (I : Type u) : Boundary I → Boundary I → Type u
  | box (a b : Boundary I) : Diagram I a b
  | identity (a : Boundary I) : Diagram I a a
  | reframe {a b x y} : Move I x a → Move I b y → Diagram I a b → Diagram I x y
  | parallel {a b x y} : Diagram I a b → Diagram I x y → Diagram I (a ⋆ᵇ x) (b ⋆ᵇ y)
  | after {a b x} (k : Frame I) :
      Diagram I x (k.plug a) → Diagram I a b → Diagram I x (k.plug b)
  | before {a b x} (k : Frame I) :
      Diagram I a b → Diagram I (k.plug b) x → Diagram I (k.plug a) x
  | forward {a b x y z} :
      Diagram I a (x ⋆ᵇ y) → Diagram I (y ⋆ᵇ z) b → Diagram I (a ⋆ᵇ z) (x ⋆ᵇ b)
  | backward {a b x y z} :
      Diagram I a (y ⋆ᵇ z) → Diagram I (x ⋆ᵇ y) b → Diagram I (x ⋆ᵇ a) (b ⋆ᵇ z)

namespace Diagram
variable {a b x y z : Boundary I}

def seq (f : Diagram I x y) (g : Diagram I y z) : Diagram I x z :=
  after .hole f g

def Label : {a b : Boundary I} → Diagram I a b → Type w
  | _, _, box a b => a.obj c ⟶ b.obj c
  | _, _, identity _ => PUnit
  | _, _, reframe _ _ f => Label f
  | _, _, parallel f g => Label f × Label g
  | _, _, after _ f g => Label f × Label g
  | _, _, before _ f g => Label f × Label g
  | _, _, forward f g => Label f × Label g
  | _, _, backward f g => Label f × Label g

def value : {a b : Boundary I} → (s : Diagram I a b) → s.Label c → (a.obj c ⟶ b.obj c)
  | _, _, box _ _, f => f
  | _, _, identity _, _ => 𝟙 _
  | _, _, reframe e t f, u => (e.iso c).hom ≫ value f u ≫ (t.iso c).hom
  | _, _, parallel f g, u => value f u.1 ⊗ₘ value g u.2
  | _, _, after k f g, u => value f u.1 ≫ k.place c (value g u.2)
  | _, _, before k f g, u => k.place c (value f u.1) ≫ value g u.2
  | _, _, @forward _ _ _ x _ z f g, u =>
      value f u.1 ▷ z.obj c ≫ (α_ _ _ _).hom ≫ x.obj c ◁ value g u.2
  | _, _, @backward _ _ _ x _ z f g, u =>
      x.obj c ◁ value f u.1 ≫ (α_ _ _ _).inv ≫ value g u.2 ▷ z.obj c

def transport : {a b : Boundary I} → (s : Diagram I a b) →
    s.Label c → s.Label (F.obj ∘ c)
  | _, _, box a b, f => conjugate c F (a := a) (b := b) f
  | _, _, identity _, _ => PUnit.unit
  | _, _, reframe _ _ f, u => transport f u
  | _, _, parallel f g, u => (transport f u.1,transport g u.2)
  | _, _, after _ f g, u => (transport f u.1,transport g u.2)
  | _, _, before _ f g, u => (transport f u.1,transport g u.2)
  | _, _, forward f g, u => (transport f u.1,transport g u.2)
  | _, _, backward f g, u => (transport f u.1,transport g u.2)

/-- Equation (3.1) for a given functor and given wire objects. -/
def Preserved (s : Diagram I a b) :=
  ∀ u : s.Label c, s.value (F.obj ∘ c) (s.transport c F u) =
    conjugate c F (s.value c u)

end Diagram
end CatLib.StringDiagram
