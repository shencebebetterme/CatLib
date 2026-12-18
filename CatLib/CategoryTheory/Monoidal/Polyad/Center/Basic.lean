/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:26:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Colimits
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Tensor
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Centralizers indexed by homogeneous components -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false

/-- A system of coends over homogeneous components. We index the
test objects by inverse degree. If A has degree g⁻¹ then its right
dual has degree g, and the coefficient is Aᘁ ⊗ (X ⊗ A).
No decomposition or finiteness condition is needed for the polyad laws. -/
structure GradedCentralizer (G C : Type*) [Group G] [Category* C] [MonoidalCategory C] where
  P : G → ObjectProperty C
  one : P 1 (𝟙_ C)
  prod {g h k : G} {A B : C} (p : g * h = k) : P h A → P g B → P k (A ⊗ B)
  coend (g : G) : Relative (P g).ι

end CatLib
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}

abbrev functor (g : G) := (S.coend g).functor
abbrev obj (g : G) (X : C) := (S.coend g X).obj

def part (X : C) (a : S.P g A) : X ⊗ A ⟶ A ⊗ S.obj g X :=
  (S.coend g X).part.app ⟨A,a⟩

@[reassoc] theorem natural (X : C) (a : S.P g A) (b : S.P g B) (f : A ⟶ B) :
    X ◁ f ≫ S.part X b = S.part X a ≫ f ▷ S.obj g X :=
  (S.coend g X).part.naturality (ObjectProperty.homMk (X := ⟨A,a⟩) (Y := ⟨B,b⟩) f)

@[reassoc] theorem map_part (a : S.P g A) (f : X ⟶ Y) :
    S.part X a ≫ A ◁ (S.functor g).map f = f ▷ A ≫ S.part Y a :=
  (S.coend g).natural f ⟨A,a⟩

theorem ext {f d : S.obj g X ⟶ Y}
    (e : ∀ ⦃A : C⦄ (a : S.P g A), S.part X a ≫ A ◁ f = S.part X a ≫ A ◁ d) : f = d :=
  (S.coend g X).hom_ext (fun A => e A.property)

def desc (u : ∀ ⦃A : C⦄, S.P g A → (X ⊗ A ⟶ A ⊗ Y))
    (e : ∀ ⦃A B : C⦄ (a : S.P g A) (b : S.P g B) (f : A ⟶ B),
      X ◁ f ≫ u b = u a ≫ f ▷ Y) : S.obj g X ⟶ Y :=
  (S.coend g X).desc { app A := u A.property, naturality A B f := e A.property B.property f.hom }

@[reassoc] theorem fac (u : ∀ ⦃A : C⦄, S.P g A → (X ⊗ A ⟶ A ⊗ Y))
    (e) (a : S.P g A) : S.part X a ≫ A ◁ S.desc u e = u a :=
  (S.coend g X).fac _ ⟨A,a⟩

variable [RightRigidCategory C]

theorem tensor_ext {f d : S.obj g X ⊗ Y ⟶ Z}
    (e : ∀ ⦃A : C⦄ (a : S.P g A),
      S.part X a ▷ Y ≫ (α_ _ _ _).hom ≫ A ◁ f =
        S.part X a ▷ Y ≫ (α_ _ _ _).hom ≫ A ◁ d) : f = d := by
  apply ((S.coend g X).tensor Y).hom_ext
  intro A
  change (_ ▷ Y ≫ _) ≫ _ = (_ ▷ Y ≫ _) ≫ _
  erw [assoc,assoc,e A.property]
  rfl

def joined (p : g * h = k) (X : C) (b : S.P g B) :
    Family (((S.P h).ι ⋙ tensorLeft X) ⋙ tensorRight B) (S.P h).ι (B ⊗ S.obj k X) where
  app A := (α_ X A.obj B).hom ≫ S.part X (S.prod p A.property b) ≫ (α_ _ _ _).hom
  naturality A A' f := by
    change (X ◁ f.hom) ▷ B ≫ _ = (_ ≫ _ ≫ _) ≫ f.hom ▷ _
    rw [associator_naturality_middle_assoc,S.natural_assoc X (S.prod p A.property b),
      associator_naturality_left,assoc,assoc]

/-- A homogeneous test object carries one coend into the next. -/
def cross (p : g * h = k) (X : C) (b : S.P g B) : S.obj h X ⊗ B ⟶ B ⊗ S.obj k X :=
  ((S.coend h X).tensor B).desc (S.joined p X b)

@[reassoc] theorem part_cross (p : g * h = k) (X : C) (a : S.P h A) (b : S.P g B) :
    S.part X a ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ S.cross p X b =
      (α_ _ _ _).hom ≫ S.part X (S.prod p a b) ≫ (α_ _ _ _).hom :=
  (assoc _ _ _).symm.trans (((S.coend h X).tensor B).fac (S.joined p X b) ⟨A,a⟩)

@[reassoc] theorem cross_nat (p : g * h = k) (X : C) (a : S.P g A) (b : S.P g B) (f : A ⟶ B) :
    S.obj h X ◁ f ≫ S.cross p X b = S.cross p X a ≫ f ▷ S.obj k X := by
  apply S.tensor_ext
  intro E d
  rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_right_assoc,
    ← whisker_exchange_assoc,S.part_cross,S.part_cross_assoc,associator_naturality_right_assoc,
    S.natural_assoc X (S.prod p d a),associator_naturality_middle]

end CatLib.GradedCentralizer
