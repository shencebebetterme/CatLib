/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:46:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.MiddleHopf
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.CoalgebraEquivalence
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Preservation
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The comparison from a comonadic left pre-Hopf adjunction to comodules -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a

def MiddleStable (F : C ⥤ D) [F.OplaxMonoidal] : Prop :=
  ∀ X Y, PreservesLimit (parallelPair (r F X ▷ F.obj Y ≫ (α_ _ _ _).hom)
    (F.obj X ◁ l F Y)) (tensorLeft (F.obj (𝟙_ C)))


open LaxCentralCoalgebra
variable [U.Monoidal] [a.IsMonoidal] [∀ X, IsIso (u a X)]
    [(Comonad.comparison a).IsEquivalence]
attribute [local instance] coalgebra

def K : C ≌ Comodule H :=
  (Comonad.comparison a).asEquivalence.trans (pushEquivalence (comparison a))

variable (X Y : C)

omit [U.Monoidal] [a.IsMonoidal] in
theorem K_co : ((K a).functor.obj X).a = l F X := u_free a X

theorem K_right : (central a).rightCoaction ((K a).functor.obj X) = r F X := by
  rw [rightCoaction,K_co]
  exact s_free a X

theorem K_first :
    (central a).first ((K a).functor.obj X) ((K a).functor.obj Y) =
      r F X ▷ F.obj Y ≫ (α_ _ _ _).hom := by
  rw [first,K_right]
  rfl

omit [U.Monoidal] [a.IsMonoidal] in
theorem K_second :
    second ((K a).functor.obj X) ((K a).functor.obj Y) = F.obj X ◁ l F Y := by
  rw [second,K_co]
  rfl

def K_product (p : MiddleLimit F) :
    (central a).Product ((K a).functor.obj X) ((K a).functor.obj Y) where
  obj := (K a).functor.obj (X ⊗ Y)
  incl := δ F X Y
  condition := by rw [K_first,K_second]; exact middle F X Y
  limit := by
    apply changeFork (p X Y).some rfl (K_first a X Y) (K_second a X Y)
  coaction := by
    rw [K_co,K_co]
    exact l_tensor F X Y

end CatLib.Bimonad.Induced
