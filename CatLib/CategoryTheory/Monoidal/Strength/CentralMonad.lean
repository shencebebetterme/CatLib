/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:25:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Strength.Monoidal
public import CatLib.CategoryTheory.Monoidal.Strength.Multiplication

/-! # Tensoring by a commutative central monoid is a monoidal monad -/

@[expose] public section
noncomputable section
namespace CatLib.CentralStrength
open CategoryTheory Category MonoidalCategory MonObj MonadExtension
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M] (X Y Z : C)
local notation "P" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
set_option maxHeartbeats 700000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def strengths : CommutingStrengths (P) where
  l := l M
  r := r M
  l₁ {U V} f Z := by
    change (f ▷ (Z ⊗ M)) ≫ (α_ V Z M).inv = (α_ U Z M).inv ≫ (f ▷ Z) ▷ M
    monoidal
  l₂ X {U V} f := by
    change X ◁ (f ▷ M) ≫ (α_ X V M).inv = (α_ X U M).inv ≫ (X ◁ f) ▷ M
    monoidal
  r₁ {U V} f Z := by
    change (f ▷ M) ▷ Z ≫ r M V Z = r M U Z ≫ (f ▷ Z) ▷ M
    unfold r
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal
  r₂ := natural M
  lu X Y := by
    change X ◁ ((ρ_ Y).inv ≫ Y ◁ η[M]) ≫ (α_ X Y M).inv =
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η[M]
    monoidal
  ru := unit_r M
  lm X Y := by
    change X ◁ ((α_ Y M M).hom ≫ Y ◁ μ[M]) ≫ (α_ X Y M).inv =
      (α_ X (Y ⊗ M) M).inv ≫ (α_ X Y M).inv ▷ M ≫
        (α_ (X ⊗ Y) M M).hom ≫ (X ⊗ Y) ◁ μ[M]
    monoidal
  rm := rm M
  ll X Y Z := by
    change (α_ (X ⊗ Y) Z M).inv ≫ (α_ X Y Z).hom ▷ M =
      (α_ X Y (Z ⊗ M)).hom ≫ X ◁ (α_ Y Z M).inv ≫ (α_ X (Y ⊗ Z) M).inv
    monoidal
  rr := rr M
  lr := lr M
  left X := by
    change (α_ (𝟙_ C) X M).inv ≫ (λ_ X).hom ▷ M = (λ_ (X ⊗ M)).hom
    monoidal
  right := right M
  commute := commute M

/-- Flake–Laugwitz–Posur, Theorem 5.6. -/
@[instance_reducible] def monoidalMonad : IsMonoidalMonad (P) := (strengths M).monoidal

attribute [local instance] monoidalMonad

theorem tensorator :
    Functor.LaxMonoidal.μ (P).toFunctor X Y =
      (α_ (X ⊗ M) Y M).inv ≫
        ((α_ X M Y).hom ≫ X ◁ ((σ).β Y).hom ≫ (α_ X Y M).inv) ▷ M ≫
        (α_ (X ⊗ Y) M M).hom ≫ (X ⊗ Y) ◁ μ[M] := rfl

end CatLib.CentralStrength
