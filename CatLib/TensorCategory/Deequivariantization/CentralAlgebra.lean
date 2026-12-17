/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:28:01 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Central
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # The commutative central function algebra

Every evaluation map is relative central. Testing after evaluations
lifts the unit and pointwise multiplication to `Z(Cᴳ)` and proves braided
commutativity, even if the original category has no braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction MonObj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G : Type*} [Group G] [Finite G] (C : Type*) [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]
  [MonoidalPreadditive C]

local notation "A" => regularAlgebra G C
local notation "U" => forget G C
local notation "E" => EquivariantObject G C
local notation "R" => regularCentral G C
local notation "P" => RelativeCenter.push (forget G C)

/-- The evaluation `ev_g : U Ind 𝟙 ⟶ 𝟙` as a morphism in the relative center of `U`. -/
def centralEval (g : G) : (P).obj (R) ⟶ 𝟙_ (RelativeCenter (U)) where
  f := regularEval C g
  comm Y := by
    change regularEval C g ▷ Y.obj ≫ (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv =
      (𝟙 _ ≫ (((R).2.β Y).hom).hom ≫ 𝟙 _) ≫ Y.obj ◁ regularEval C g
    rw [Category.id_comp, Category.comp_id, crossing_regularEval]

/-- An equivariant map to `Ind 𝟙` is central if all its coordinates are relative central. -/
def centralOfCoordinates (X : Center E) (f : X.1 ⟶ (A).X)
    (p : ∀ _ : G, (P).obj X ⟶ 𝟙_ (RelativeCenter (U)))
    (hp : ∀ g, f.hom ≫ regularEval C g = (p g).f) : X ⟶ (R) where
  f := f
  comm Y := by
    apply Hom.ext
    change (f.hom ⊗ₘ 𝟙 Y.obj) ≫ (((R).2.β Y).hom).hom =
      ((X.2.β Y).hom).hom ≫ (𝟙 Y.obj ⊗ₘ f.hom)
    rw [tensorHom_id, id_tensorHom]
    apply regularEval_ext C Y.obj
    intro g
    rw [Category.assoc, crossing_regularEval, ← Category.assoc,
      ← comp_whiskerRight, hp, Category.assoc, ← whiskerLeft_comp, hp]
    have h := (p g).comm Y
    change (p g).f ▷ Y.obj ≫ (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv =
      (𝟙 _ ≫ ((X.2.β Y).hom).hom ≫ 𝟙 _) ≫ Y.obj ◁ (p g).f at h
    rw [Category.id_comp, Category.comp_id] at h
    exact h

variable (G)

/-- The function `1` is central since every evaluation sends it to the identity. -/
def centralOne : 𝟙_ (Center E) ⟶ (R) :=
  centralOfCoordinates C _ η[(A).X] (fun _ => (RelativeCenter.pushUnitIso (U)).inv)
    (fun g => regular_one_eval C g)

/-- Pointwise multiplication is a central morphism. -/
def centralMul : (R) ⊗ (R) ⟶ (R) :=
  centralOfCoordinates C _ μ[(A).X] (fun g =>
    (RelativeCenter.pushTensorIso (U) (R) (R)).inv ≫
      (centralEval C g ⊗ₘ centralEval C g) ≫ (λ_ (𝟙_ (RelativeCenter (U)))).hom) (fun g => by
    rw [regular_mul_eval]
    change _ = 𝟙 _ ≫ (regularEval C g ▷ (A).X.obj ≫ (𝟙_ C) ◁ regularEval C g) ≫
      (λ_ (𝟙_ C)).hom
    rw [Category.id_comp, tensorHom_def])

/-- The canonical algebra in `Z(Cᴳ)` has the same structure maps as `regularAlgebra`. -/
instance regularCentralMon : MonObj (R) where
  one := centralOne G C
  mul := centralMul G C
  one_mul := Center.ext _ _ (MonObj.one_mul (A).X)
  mul_one := Center.ext _ _ (MonObj.mul_one (A).X)
  mul_assoc := Center.ext _ _ (MonObj.mul_assoc (A).X)

/-- Pointwise multiplication is unchanged by the center braiding. -/
instance regularCentralComm : IsCommMonObj (R) where
  mul_comm := by
    apply Center.ext
    apply Hom.ext
    change (((R).2.β (A).X).hom).hom ≫ μ[(A).X].hom = μ[(A).X].hom
    apply biproduct.hom_ext
    intro g
    apply (cancel_mono (Functor.OplaxMonoidal.η (act C g))).mp
    simp only [Category.assoc, ← regularEval_eq, regular_mul_eval]
    conv_lhs => rw [tensorHom_def', Category.assoc, crossing_regularEval_assoc]
    rw [tensorHom_def]
    monoidal

/-- The commutative algebra of functions on `G` in the Drinfeld center of `Cᴳ`. -/
def centralFunctionAlgebra : CommMon (Center E) where
  X := regularCentral G C

end CatLib.EquivariantObject
