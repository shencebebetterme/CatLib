/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:58:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Ambient


/-! # Finite sums and two-term presentations by projective generators
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Type u} {C : Type v} [Category.{u} C] [Abelian C] (G : X → C)

/-- Iterated finite direct sums of the chosen objects. -/
inductive Sums : C → Prop
  | single (A : X) : Sums (G A)
  | two {A B : C} (a : Sums A) (b : Sums B) : Sums (A ⊞ B)
  | sum {J : Type u} [Finite J] (f : J → C) (h : ∀ j, Sums (f j)) : Sums (⨁ f)

variable {G} [∀ A, Projective (G A)]

theorem Sums.projective {M : C} (h : Sums G M) : Projective M := by
  induction h with
  | single _ => infer_instance
  | two _ _ _ _ => infer_instance
  | sum _ _ _ => infer_instance

variable (G) in
/-- A cokernel of an arrow between finite sums. -/
structure Presentation (M : C) where
  A : C
  B : C
  left : Sums G A
  right : Sums G B
  f : A ⟶ B
  π : B ⟶ M
  zero : f ≫ π = 0
  coker : Coker f π

namespace Presentation

variable {M : C} (p : Presentation G M)

instance : Epi p.π :=
  ⟨fun a b h => (p.coker _ (p.π ≫ b) (by rw [← assoc,p.zero,zero_comp])).unique h rfl⟩

instance : Projective p.A := p.left.projective
instance : Projective p.B := p.right.projective

/-- An iterated sum has a presentation by the zero map. -/
def of_sum (h : Sums G M) : Presentation G M where
  A := M
  B := M
  left := h
  right := h
  f := 0
  π := 𝟙 M
  zero := zero_comp
  coker := fun _ a _ => ⟨a,id_comp a,fun b hb => (id_comp b).symm.trans hb⟩

/-- Change the cokernel object by an isomorphism. -/
def of_iso {N : C} (e : M ≅ N) : Presentation G N where
  A := p.A
  B := p.B
  left := p.left
  right := p.right
  f := p.f
  π := p.π ≫ e.hom
  zero := by rw [← assoc,p.zero,zero_comp]
  coker := by
    intro Z a ha
    obtain ⟨b,hb,_⟩ := p.coker Z a ha
    refine ⟨e.inv ≫ b,?_,fun c hc => ?_⟩
    · dsimp only
      rw [assoc,Iso.hom_inv_id_assoc,hb]
    · exact (cancel_epi (p.π ≫ e.hom)).mp
        (hc.trans (by rw [assoc,Iso.hom_inv_id_assoc,hb]))

end Presentation

end CatLib.Kelly.Finite
