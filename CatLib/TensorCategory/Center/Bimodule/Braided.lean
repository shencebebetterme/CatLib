/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:34:15 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Functor
public import CatLib.TensorCategory.Center.Bimodule.Intertwining
public import CatLib.CategoryTheory.Monoidal.BraidedEquivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Braided tensor structure of Schauenburg induction

The comparison maps are uniquely determined by what they do on the
unit and on pairs of generators. The coherence equations reduce to
the corresponding equations in the center of the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (A)
local notation "F" => inductionFunctor A
local notation "p" => induction_presents A

def unitIso : 𝟙_ (Center (Modules A)) ≅ (F).obj (𝟙_ _) :=
  (unit_presents A).iso ((p) (𝟙_ _))

def tensorIso (Z W : Center C) :
    (F).obj Z ⊗ (F).obj W ≅ (F).obj (Z ⊗ W) :=
  (((p) Z).tensor ((p) W)).iso ((p) (Z ⊗ W))

theorem over_unit : (unit_presents A).Over ((p) (𝟙_ _)) (unitIso A).hom (𝟙 _) :=
  (unit_presents A).over_iso _

theorem over_tensor (Z W : Center C) :
    (((p) Z).tensor ((p) W)).Over ((p) (Z ⊗ W)) (tensorIso A Z W).hom (𝟙 _) :=
  (((p) Z).tensor ((p) W)).over_iso _

theorem over_map {Z W : Center C} (f : Z ⟶ W) :
    ((p) Z).Over ((p) W) ((F).map f) f := map_generator A f

/-- The strong monoidal structure on induction from the base center. -/
def coreMonoidal : (F).CoreMonoidal where
  εIso := unitIso A
  μIso := tensorIso A
  μIso_hom_natural_left {Z W} f V :=
    (((over_map A f).whiskerRight ((p) V)).comp (over_tensor A W V)).ext_of_eq
      ((over_tensor A Z V).comp (over_map A (f ▷ V))) (by simp)
  μIso_hom_natural_right {Z W} V f :=
    (((over_map A f).whiskerLeft ((p) V)).comp (over_tensor A V W)).ext_of_eq
      ((over_tensor A V Z).comp (over_map A (V ◁ f))) (by simp)
  associativity Z W V :=
    (((over_tensor A Z W).whiskerRight ((p) V)).comp
      ((over_tensor A (Z ⊗ W) V).comp (over_map A (α_ Z W V).hom))).ext_of_eq
      ((((p) Z).over_assoc ((p) W) ((p) V)).comp
        (((over_tensor A W V).whiskerLeft ((p) Z)).comp (over_tensor A Z (W ⊗ V))))
      (by simp)
  left_unitality Z :=
    ((p) Z).over_left.ext_of_eq
      (((over_unit A).whiskerRight ((p) Z)).comp
        ((over_tensor A (𝟙_ _) Z).comp (over_map A (λ_ Z).hom))) (by simp)
  right_unitality Z :=
    ((p) Z).over_right.ext_of_eq
      (((over_unit A).whiskerLeft ((p) Z)).comp
        ((over_tensor A Z (𝟙_ _)).comp (over_map A (ρ_ Z).hom))) (by simp)

instance monoidal : (F).Monoidal := (coreMonoidal A).toMonoidal

instance braided : (F).Braided where
  braided Z W :=
    ((over_tensor A Z W).comp (over_map A (β_ Z W).hom)).ext_of_eq
      ((((p) Z).over_braiding ((p) W)).comp (over_tensor A W Z)) (by simp)

open Functor.LaxMonoidal MonObj

@[reassoc] theorem unit_generator :
    η[A] ≫ (ε (F)).f.hom = generator A (𝟙_ (Center C)) :=
  (Eq.trans (over_unit A) (id_comp _))

@[reassoc] theorem tensor_generator (Z W : Center C) :
    pair (generator A Z) (generator A W) ≫ (Functor.LaxMonoidal.μ (F) Z W).f.hom = generator A (Z ⊗ W) :=
  (Eq.trans (over_tensor A Z W) (id_comp _))

end CatLib.BimoduleCenter
