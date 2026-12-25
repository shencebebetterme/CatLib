/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:59:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Relations


/-! # The cokernel presentation for the colimit of a finite diagram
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
variable {G} [∀ A, Projective (G A)] {J : Type u} [SmallCategory J] [FinCategory J]
  {D : J ⥤ C} (p : ∀ j, Presentation G (D.obj j))

namespace Diagram

def quotient (c : Cocone D) : V p ⟶ c.pt :=
  biproduct.desc (fun j => (p j).π ≫ c.ι.app j)

omit [∀ A, Projective (G A)] in
@[reassoc]
theorem quotient_ι (c : Cocone D) (j : J) :
    ι p j ≫ quotient p c = (p j).π ≫ c.ι.app j :=
  biproduct.ι_desc _ _

theorem condition (c : Cocone D) : map p ≫ quotient p c = 0 := by
  apply (relation p _).mpr
  constructor
  · intro j
    rw [quotient_ι,← assoc,(p j).zero,zero_comp]
  · intro a
    rw [quotient_ι,quotient_ι,move_π_assoc,c.w]

theorem cokernel {c : Cocone D} (hc : IsColimit c) : Coker (map p) (quotient p c) := by
  intro Z a ha
  obtain ⟨l,r⟩ := (relation p _).mp ha
  choose b hb using fun j => ((p j).coker _ _ (l j)).exists
  let t : Cocone D :=
    { pt := Z
      ι :=
        { app j := b j
          naturality i j f := by
            change D.map f ≫ b j = b i ≫ 𝟙 _
            rw [comp_id]
            apply (cancel_epi (p i).π).mp
            have e : ι p i ≫ a = move p (Arrow.mk f) ≫ ι p j ≫ a := r (Arrow.mk f)
            rw [hb,e,← hb j]
            exact (move_π_assoc p (Arrow.mk f) (b j)).symm } }
  refine ⟨hc.desc t,?_,fun d hd => hc.hom_ext fun j => ?_⟩
  · apply biproduct.hom_ext'
    intro j
    rw [quotient_ι_assoc,hc.fac]
    exact hb j
  · rw [hc.fac]
    apply (cancel_epi (p j).π).mp
    rw [← quotient_ι_assoc,show quotient p c ≫ d = a from hd]
    exact (hb j).symm

/-- A colimit of finitely presented objects is finitely presented. -/
def presentation {c : Cocone D} (hc : IsColimit c) : Presentation G c.pt where
  A := R p
  B := V p
  left := .two (.sum _ (fun j => (p j).left)) (.sum _ (fun a => (p a.left).right))
  right := .sum _ (fun j => (p j).right)
  f := map p
  π := quotient p c
  zero := condition p c
  coker := cokernel p hc

end Diagram

end CatLib.Kelly.Finite
