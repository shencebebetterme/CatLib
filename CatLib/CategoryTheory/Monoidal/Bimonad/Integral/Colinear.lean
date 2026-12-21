/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:33:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Slide

/-! # Dual morphisms and colinearity -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

variable {X Y B D : C} [ExactPairing X Y]

namespace Slide
variable {r : X ⟶ X ⊗ B} {l : Y ⟶ B ⊗ Y} (s : Slide r l)
include s

theorem unique_left {l' : Y ⟶ B ⊗ Y} (t : Slide r l') : l = l' :=
  cupRight (X := X) ((Eq.symm s).trans t)

theorem unique_right {r' : X ⟶ X ⊗ B} (t : Slide r' l) : r = r' := by
  apply cupLeft (Y := Y)
  apply (cancel_mono (α_ X B Y).hom).mp
  rw [assoc,assoc]
  exact Eq.trans s (Eq.symm t)

theorem counit (ε : B ⟶ 𝟙_ C) :
    r ≫ X ◁ ε ≫ (ρ_ X).hom = 𝟙 _ ↔ l ≫ ε ▷ Y ≫ (λ_ Y).hom = 𝟙 _ := by
  rw [← assoc,← assoc,← Iso.eq_comp_inv,← Iso.eq_comp_inv, id_comp,id_comp]
  have h := s.post ε
  constructor
  · intro e
    rw [e] at h
    exact h.unique_left one
  · intro e
    rw [e] at h
    exact h.unique_right one

theorem coassoc (δ : B ⟶ B ⊗ B) :
    r ≫ X ◁ δ = r ≫ r ▷ B ≫ (α_ _ _ _).hom ↔
    l ≫ δ ▷ Y = l ≫ B ◁ l ≫ (α_ _ _ _).inv := by
  have h := s.post δ
  constructor
  · intro e
    rw [e] at h
    exact h.unique_left s.twice
  · intro e
    rw [e] at h
    exact h.unique_right s.twice

variable {X' Y' : C} [ExactPairing X' Y'] {r' : X' ⟶ X' ⊗ B} {l' : Y' ⟶ B ⊗ Y'}

theorem colinear (t : Slide r' l') {f : X ⟶ X'} {g : Y' ⟶ Y}
    (e : η_ X Y ≫ f ▷ Y = η_ X' Y' ≫ X' ◁ g) :
    f ≫ r' = r ≫ f ▷ B ↔ g ≫ l = l' ≫ B ◁ g := by
  unfold Slide at *
  have a : η_ X Y ≫ (f ≫ r') ▷ Y ≫ (α_ X' B Y).hom =
      η_ X' Y' ≫ X' ◁ (l' ≫ B ◁ g) := by
    rw [comp_whiskerRight,assoc,← assoc,e,assoc,whisker_exchange_assoc]
    calc
      _ = (η_ X' Y' ≫ r' ▷ Y' ≫ (α_ X' B Y').hom) ≫ X' ◁ (B ◁ g) := by monoidal
      _ = _ := by rw [t]; monoidal
  have b : η_ X Y ≫ (r ≫ f ▷ B) ▷ Y ≫ (α_ X' B Y).hom =
      η_ X' Y' ≫ X' ◁ (g ≫ l) := by
    calc
      _ = (η_ X Y ≫ r ▷ Y ≫ (α_ X B Y).hom) ≫ f ▷ (B ⊗ Y) := by monoidal
      _ = _ := by rw [s,assoc,whisker_exchange,← assoc,e]; monoidal
  constructor
  · intro h
    apply cupRight (X := X')
    rw [← b,← a,h]
  · intro h
    apply cupLeft (Y := Y)
    apply (cancel_mono (α_ X' B Y).hom).mp
    rw [assoc,assoc,a,b,h]

end Slide
end CatLib.Bimonad.Integral
