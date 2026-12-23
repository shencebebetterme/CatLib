/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:56:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal

/-! # The centralizer of an arbitrary endofunctor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : C ⥤ C} (P : Centralizer T)
variable {X Y W : C}

def map (f : X ⟶ Y) : (P X).obj ⟶ (P Y).obj :=
  (P X).desc
    { app A := f ▷ A ≫ (P Y).part.app A
      naturality A B g := by
        change X ◁ g ≫ _ ≫ _ = (_ ≫ _) ≫ T.map g ▷ _
        rw [whisker_exchange_assoc,assoc]
        exact congrArg (f ▷ A ≫ ·) ((P Y).part.naturality g) }

@[reassoc]
theorem natural (f : X ⟶ Y) (A : C) :
    (P X).part.app A ≫ T.obj A ◁ P.map f = f ▷ A ≫ (P Y).part.app A :=
  (P X).fac _ A

@[reassoc]
theorem part_nat (X : C) (f : Y ⟶ W) :
    X ◁ f ≫ (P X).part.app W = (P X).part.app Y ≫ T.map f ▷ (P X).obj :=
  (P X).part.naturality f

theorem map_unique (f : X ⟶ Y) (g : (P X).obj ⟶ (P Y).obj)
    (e : ∀ A, (P X).part.app A ≫ T.obj A ◁ g = f ▷ A ≫ (P Y).part.app A) :
    g = P.map f := (P X).hom_ext fun A => (e A).trans (P.natural f A).symm

def functor : C ⥤ C where
  obj X := (P X).obj
  map := P.map
  map_id X := by symm; apply P.map_unique; intro; simp
  map_comp f g := by
    symm
    apply P.map_unique
    intro A
    rw [comp_whiskerRight,whiskerLeft_comp,P.natural_assoc,P.natural,assoc]

variable (Q : Centralizer T)

def comparison : P.functor ≅ Q.functor :=
  NatIso.ofComponents (fun X => (P X).iso (Q X)) (by
    intro X Y f
    apply (P X).hom_ext
    intro A
    change _ ≫ _ ◁ (P.map f ≫ (P Y).desc (Q Y).part) =
      _ ≫ _ ◁ ((P X).desc (Q X).part ≫ Q.map f)
    rw [whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,Universal.fac,
      Universal.fac_assoc,Q.natural])

theorem comparison_spec (X A : C) :
    (P X).part.app A ≫ T.obj A ◁ (P.comparison Q).hom.app X = (Q X).part.app A :=
  (P X).fac _ A

theorem comparison_unique (e : P.functor ≅ Q.functor)
    (h : ∀ X A, (P X).part.app A ≫ T.obj A ◁ e.hom.app X = (Q X).part.app A) :
    e = P.comparison Q := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact (P X).hom_ext fun A => (h X A).trans (P.comparison_spec Q X A).symm

end Centralizer
end CatLib.HopfDouble
