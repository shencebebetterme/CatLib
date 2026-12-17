/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:53:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusPairing

/-! # Bracketed boundaries and conjugation of a multi-input morphism

Internal unit leaves are allowed. The comparison on a single wire is
the identity. On the empty boundary it uses the lax unit or oplax counit.
-/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v w v' w'
variable {I : Type u} {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {D : Type v'} [Category.{w'} D] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]

inductive Boundary (I : Type u) where
  | empty
  | wire (i : I)
  | pair (x y : Boundary I)
  deriving DecidableEq

namespace Boundary
scoped infixr:62 " ⋆ᵇ " => CatLib.StringDiagram.Boundary.pair

def width : Boundary I → ℕ
  | empty => 0
  | wire _ => 1
  | pair x y => x.width + y.width

def obj : Boundary I → C
  | empty => 𝟙_ C
  | wire i => c i
  | pair x y => obj x ⊗ obj y

def join : (p : Boundary I) → p.obj (F.obj ∘ c) ⟶ F.obj (p.obj c)
  | empty => ε F
  | wire _ => 𝟙 _
  | pair x y => (join x ⊗ₘ join y) ≫ μ F _ _

def split : (p : Boundary I) → F.obj (p.obj c) ⟶ p.obj (F.obj ∘ c)
  | empty => η F
  | wire _ => 𝟙 _
  | pair x y => δ F _ _ ≫ (split x ⊗ₘ split y)

/-- On a seam between two vertices, the split followed by the join
must cancel. This is automatic on a wire. -/
def Cancels (p : Boundary I) := p.split c F ≫ p.join c F = 𝟙 _

theorem cancels_wire (i : I) : (wire i).Cancels c F := Category.id_comp _

theorem cancels_pair [IsSeparableFrobenius F] {x y : Boundary I}
    (a : x.Cancels c F) (b : y.Cancels c F) : (x ⋆ᵇ y).Cancels c F := by
  unfold Cancels at *
  simp only [split,join,Category.assoc,tensorHom_comp_tensorHom_assoc,a,b,tensorHom_id,
    id_whiskerRight,Category.id_comp,IsSeparableFrobenius.separable]
  rfl

/-- A nonempty word written without formal unit factors. -/
inductive Positive : Boundary I → Prop
  | wire (i : I) : Positive (.wire i)
  | pair {x y : Boundary I} : Positive x → Positive y → Positive (.pair x y)

theorem Positive.width_pos {x : Boundary I} (h : x.Positive) : 0 < x.width := by
  induction h with
  | wire => exact Nat.zero_lt_one
  | pair _ _ a b => simp only [width]; omega

theorem Positive.cancels [IsSeparableFrobenius F] {x : Boundary I} (h : x.Positive) :
    x.Cancels c F := by
  induction h with
  | wire => apply cancels_wire
  | pair _ _ a b => exact cancels_pair c F a b

variable {a b : Boundary I}

def conjugate (f : a.obj c ⟶ b.obj c) : a.obj (F.obj ∘ c) ⟶ b.obj (F.obj ∘ c) :=
  a.join c F ≫ F.map f ≫ b.split c F

end Boundary
end CatLib.StringDiagram
