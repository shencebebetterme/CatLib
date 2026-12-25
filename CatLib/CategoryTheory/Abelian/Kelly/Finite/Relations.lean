/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:59:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Presentation


/-! # Presenting a finite diagram with generators and relations

One block enforces the relations at each object. A second block
identifies each generator with its image along each arrow.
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

abbrev generators (j : J) := (p j).B
abbrev relations (j : J) := (p j).A
abbrev sources (a : Arrow J) := (p a.left).B

def move (a : Arrow J) : (p a.left).B ⟶ (p a.right).B :=
  Projective.factorThru ((p a.left).π ≫ D.map a.hom) (p a.right).π

omit [FinCategory J] in
@[reassoc]
theorem move_π (a : Arrow J) :
    move p a ≫ (p a.right).π = (p a.left).π ≫ D.map a.hom :=
  Projective.factorThru_comp _ _

abbrev ι (j : J) := biproduct.ι (generators p) j
abbrev R := (⨁ relations p) ⊞ (⨁ sources p)
abbrev V := ⨁ generators p

def map : R p ⟶ V p :=
  biprod.desc (biproduct.desc (f := relations p) (fun j => (p j).f ≫ ι p j))
    (biproduct.desc (f := sources p) (fun a => ι p a.left - move p a ≫ ι p a.right))

theorem relation {Z : C} (f : V p ⟶ Z) :
    map p ≫ f = 0 ↔
    (∀ j, (p j).f ≫ ι p j ≫ f = 0) ∧
    (∀ a : Arrow J, ι p a.left ≫ f = move p a ≫ ι p a.right ≫ f) := by
  constructor
  · intro h
    constructor
    · intro j
      have e := congrArg (biproduct.ι (relations p) j ≫ biprod.inl ≫ ·) h
      simpa only [map,biprod.inl_desc_assoc,biproduct.ι_desc_assoc,assoc,comp_zero] using e
    · intro a
      have e := congrArg (biproduct.ι (sources p) a ≫ biprod.inr ≫ ·) h
      simpa only [map,biprod.inr_desc_assoc,biproduct.ι_desc_assoc,Preadditive.sub_comp,
        assoc,comp_zero,sub_eq_zero] using e
  · rintro ⟨l,r⟩
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'
      intro j
      simp only [map,biprod.inl_desc_assoc,biproduct.ι_desc_assoc,assoc,comp_zero,l,ι]
    · apply biproduct.hom_ext'
      intro a
      simp only [map,biprod.inr_desc_assoc,biproduct.ι_desc_assoc,Preadditive.sub_comp,
        assoc,comp_zero,sub_eq_zero,r,ι]

end Diagram

end CatLib.Kelly.Finite
