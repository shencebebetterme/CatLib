/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:21:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KleisliTensor

/-! # Commuting left and right strengths of a monad -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C}
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace MonadExtension
variable {X Y Z : C}

def lift (T : Monad C) (f : X ⟶ T.obj Y) : T.obj X ⟶ T.obj Y :=
  T.map f ≫ T.μ.app Y

omit [MonoidalCategory C]

@[reassoc] theorem pre (f : X ⟶ Y) (g : Y ⟶ T.obj Z) :
    T.map f ≫ lift T g = lift T (f ≫ g) := by rw [lift,lift,T.map_comp,assoc]

@[reassoc] theorem post (f : X ⟶ T.obj Y) (g : Y ⟶ Z) :
    lift T f ≫ T.map g = lift T (f ≫ T.map g) := by
  unfold lift
  erw [assoc,← T.μ.naturality g,T.map_comp,assoc]
  rfl

@[reassoc] theorem comp (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :
    lift T f ≫ lift T g = lift T (f ≫ lift T g) := by
  unfold lift
  erw [assoc,← T.μ.naturality_assoc g,← T.assoc,T.map_comp,T.map_comp,assoc,assoc]
  rfl

@[reassoc] theorem unit (f : X ⟶ T.obj Y) : T.η.app X ≫ lift T f = f := by
  unfold lift
  erw [← T.η.naturality_assoc,T.left_unit,comp_id]
  rfl

end MonadExtension

open MonadExtension

/-- The two strengths can be applied in either order before multiplying. -/
structure CommutingStrengths (T : Monad C) where
  l (X Y : C) : X ⊗ T.obj Y ⟶ T.obj (X ⊗ Y)
  r (X Y : C) : T.obj X ⊗ Y ⟶ T.obj (X ⊗ Y)
  l₁ {X Y : C} (f : X ⟶ Y) (Z : C) :
    f ▷ T.obj Z ≫ l Y Z = l X Z ≫ T.map (f ▷ Z)
  l₂ (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ T.map f ≫ l X Z = l X Y ≫ T.map (X ◁ f)
  r₁ {X Y : C} (f : X ⟶ Y) (Z : C) :
    T.map f ▷ Z ≫ r Y Z = r X Z ≫ T.map (f ▷ Z)
  r₂ (X : C) {Y Z : C} (f : Y ⟶ Z) :
    T.obj X ◁ f ≫ r X Z = r X Y ≫ T.map (X ◁ f)
  lu (X Y : C) : X ◁ T.η.app Y ≫ l X Y = T.η.app (X ⊗ Y)
  ru (X Y : C) : T.η.app X ▷ Y ≫ r X Y = T.η.app (X ⊗ Y)
  lm (X Y : C) : X ◁ T.μ.app Y ≫ l X Y = l X (T.obj Y) ≫ lift T (l X Y)
  rm (X Y : C) : T.μ.app X ▷ Y ≫ r X Y = r (T.obj X) Y ≫ lift T (r X Y)
  ll (X Y Z : C) :
    l (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom =
      (α_ X Y (T.obj Z)).hom ≫ X ◁ l Y Z ≫ l X (Y ⊗ Z)
  rr (X Y Z : C) :
    (r X Y ▷ Z) ≫ r (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom =
      (α_ (T.obj X) Y Z).hom ≫ r X (Y ⊗ Z)
  lr (X Y Z : C) :
    (l X Y ▷ Z) ≫ r (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom =
      (α_ X (T.obj Y) Z).hom ≫ X ◁ r Y Z ≫ l X (Y ⊗ Z)
  left (X : C) : l (𝟙_ C) X ≫ T.map (λ_ X).hom = (λ_ (T.obj X)).hom
  right (X : C) : r X (𝟙_ C) ≫ T.map (ρ_ X).hom = (ρ_ (T.obj X)).hom
  commute (X Y : C) :
    l (T.obj X) Y ≫ lift T (r X Y) = r X (T.obj Y) ≫ lift T (l X Y)

namespace CommutingStrengths
attribute [reassoc] l₁ l₂ r₁ r₂ lu ru lm rm ll rr lr commute

variable (s : CommutingStrengths T) (X Y : C)

def tensor := s.l (T.obj X) Y ≫ lift T (s.r X Y)

@[reassoc] theorem alt : s.tensor X Y = s.r X (T.obj Y) ≫ lift T (s.l X Y) :=
  s.commute X Y

@[reassoc] theorem from_left :
    (T.η.app X ▷ T.obj Y) ≫ s.tensor X Y = s.l X Y := by
  erw [s.alt,s.ru_assoc,unit]

@[reassoc] theorem from_right :
    (T.obj X ◁ T.η.app Y) ≫ s.tensor X Y = s.r X Y := by
  unfold tensor
  erw [s.lu_assoc,unit]

end CommutingStrengths

end CatLib
