/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:38:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Categories

/-! # Realizing lax central bialgebras as augmented bimonads -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace CentralBialg

def realize (A : CentralBialg C) : Augmented C where
  T := leftActionMonad C A.X
  bim := A.data.bimonad
  a := A.data.augmentation

theorem regular (A : CentralBialg C) : Augmented.regular C A.realize :=
  letI := A.data.bimonad
  A.data.regular.iso

variable {A B : CentralBialg C}

theorem multiply (f : A.X ⟶ B.X) (X : C) :
    (A.X ◁ f ▷ X ≫ f ▷ (B.X ⊗ X)) ≫ (α_ B.X B.X X).inv ≫ μ[B.X] ▷ X =
      (α_ A.X A.X X).inv ≫ ((f ⊗ₘ f) ≫ μ[B.X]) ▷ X := by
  rw [assoc,associator_inv_naturality_left_assoc,associator_inv_naturality_middle_assoc,
    MonoidalCategory.tensorHom_def',comp_whiskerRight,comp_whiskerRight,assoc]

def monadMap (f : A ⟶ B) : A.realize.T ⟶ B.realize.T where
  app X := f.f ▷ X
  naturality {X Y} g := whisker_exchange f.f g
  app_η X := by
    change ((λ_ X).inv ≫ η[A.X] ▷ X) ≫ f.f ▷ X = (λ_ X).inv ≫ η[B.X] ▷ X
    rw [assoc,← comp_whiskerRight,IsMonHom.one_hom]
  app_μ X := by
    change ((α_ A.X A.X X).inv ≫ μ[A.X] ▷ X) ≫ f.f ▷ X =
      (A.X ◁ f.f ▷ X ≫ f.f ▷ (B.X ⊗ X)) ≫ (α_ B.X B.X X).inv ≫ μ[B.X] ▷ X
    rw [assoc,← comp_whiskerRight,IsMonHom.mul_hom,multiply (A := A) (B := B)]

def realizeMap (f : A ⟶ B) : A.realize ⟶ B.realize where
  f := monadMap f
  augment X := by
    change f.f ▷ X ≫ scalar B.X X = scalar A.X X
    rw [scalar,scalar,← comp_whiskerRight_assoc,IsComonHom.hom_counit]
  tensor X Y := by
    change f.f ▷ (X ⊗ Y) ≫ B.data.split X Y = A.data.split X Y ≫ (f.f ▷ X ⊗ₘ f.f ▷ Y)
    rw [LaxCentralCoalgebra.split,LaxCentralCoalgebra.split,← comp_whiskerRight_assoc,
      IsComonHom.hom_comul,comp_whiskerRight,assoc,cross_left Y f.f f.f (f.slide X),assoc]

variable (C) in
def realization : CentralBialg C ⥤ Augmented C where
  obj := realize
  map := realizeMap
  map_id A := by
    apply Augmented.Hom.ext
    ext X
    exact id_whiskerRight A.X X
  map_comp {A B D} f g := by
    apply Augmented.Hom.ext
    ext X
    exact comp_whiskerRight f.f g.f X

instance : (realization C).Faithful where
  map_injective {A B} f g h := by
    apply Hom.ext
    apply (whiskerRight_iff _ _).mp
    exact congrArg (fun t => t.f.app (𝟙_ C)) h

end CentralBialg
end CatLib.Bimonad
