/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:03:54 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.Equivariantization

/-! # Crossed braidings on graded fusion categories

For an action `T` of `G` by tensor autoequivalences and a grading `γ`, a
crossed braiding moves a homogeneous object `X` of degree `g` past an arbitrary
`Y` by an isomorphism `X ⊗ Y ≅ T g Y ⊗ X`. We orient the tensor comparisons
as `μ : T g X ⊗ T g Y ≅ T g (X ⊗ Y)` and write `δ` for the inverse.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, section 8.24, and
Drinfeld–Gelaki–Nikshych–Ostrik, *On braided fusion categories I*, section 4.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CatLib

namespace CategoricalGroupAction

variable {G : Type*} [Group G] {C : Type*} [Category* C] [CategoricalGroupAction G C]

/-- The canonical change of order `T h (T g X) ≅ T (h * g * h⁻¹) (T h X)`. -/
def conjugationIso (C : Type*) [Category* C] [CategoricalGroupAction G C] (h g : G) :
    act C g ⋙ act C h ≅ act C h ⋙ act C (h * g * h⁻¹) :=
  mulIso C h g ≪≫ eqToIso (congrArg (act C) (show h * g = h * g * h⁻¹ * h by simp [mul_assoc])) ≪≫
    (mulIso C (h * g * h⁻¹) h).symm

/-- A coherent equivariance `Y.u` intertwines the two orders of applying `h,g`. -/
@[reassoc] theorem conjugationIso_u (Y : EquivariantObject G C) (h g : G) :
    (conjugationIso C h g).hom.app Y.obj ≫
        (act C (h * g * h⁻¹)).map (Y.u h).hom ≫ (Y.u (h * g * h⁻¹)).hom =
      (act C h).map (Y.u g).hom ≫ (Y.u h).hom := by
  rw [Y.mul, Y.mul]
  simp only [conjugationIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  have step (a b : G) (p : a = b) :
      (eqToIso (congrArg (act C) p)).hom.app Y.obj ≫ (Y.u b).hom = (Y.u a).hom := by
    subst b
    simp
  rw [step]
  simp [mul_assoc]

end CategoricalGroupAction

open CategoricalGroupAction

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- A `G`-crossed braided fusion category uses the chosen grading and tensor action
of `G` on `C`. The grading may have empty components. Faithfulness is an additional
condition in the nondegeneracy criterion for gauging. -/
structure CrossedBraiding (γ : FusionGrading k C G) where
  /-- Translation by `h` sends the component `g` to `h * g * h⁻¹`. -/
  translate (h : G) {g : G} {X : C} (hx : γ.component k C g X) :
    γ.component k C (h * g * h⁻¹) ((act C h).obj X)
  /-- The crossed braiding `X ⊗ Y ≅ T g Y ⊗ X`, natural in both variables. -/
  cross {g : G} {X : C} (hx : γ.component k C g X) (Y : C) :
    X ⊗ Y ≅ (act C g).obj Y ⊗ X
  naturality_left {g : G} {X X' : C} (hx : γ.component k C g X)
      (hx' : γ.component k C g X') (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (cross hx' Y).hom = (cross hx Y).hom ≫ (act C g).obj Y ◁ f
  naturality_right {g : G} {X Y Y' : C} (hx : γ.component k C g X) (f : Y ⟶ Y') :
    X ◁ f ≫ (cross hx Y').hom = (cross hx Y).hom ≫ (act C g).map f ▷ X
  /-- Equivariance of the crossing under `T h`, using the conjugation comparison. -/
  equivariance (h : G) {g : G} {X : C} (hx : γ.component k C g X) (Y : C) :
    μ (act C h) X Y ≫ (act C h).map (cross hx Y).hom ≫
      δ (act C h) ((act C g).obj Y) X ≫ (conjugationIso C h g).hom.app Y ▷ (act C h).obj X =
        (cross (translate h hx) ((act C h).obj Y)).hom
  /-- Crossing `X` past `Y ⊗ Z` uses the comonoidal comparison of `T g`. -/
  hexagon_forward {g : G} {X : C} (hx : γ.component k C g X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (cross hx (Y ⊗ Z)).hom ≫ δ (act C g) Y Z ▷ X ≫
      (α_ ((act C g).obj Y) ((act C g).obj Z) X).hom =
    (cross hx Y).hom ▷ Z ≫ (α_ ((act C g).obj Y) X Z).hom ≫ (act C g).obj Y ◁ (cross hx Z).hom
  /-- Crossing `X ⊗ Y` past `Z` uses `T (g * h) Z ≅ T g (T h Z)`. -/
  hexagon_reverse {g h : G} {X Y : C} (hx : γ.component k C g X) (hy : γ.component k C h Y) (Z : C) :
    (α_ X Y Z).inv ≫ (cross (γ.tensor_support hx hy) Z).hom ≫
      (mulIso C g h).inv.app Z ▷ (X ⊗ Y) ≫ (α_ ((act C g).obj ((act C h).obj Z)) X Y).inv =
    X ◁ (cross hy Z).hom ≫ (α_ X ((act C h).obj Z) Y).inv ≫ (cross hx ((act C h).obj Z)).hom ▷ Y
  /-- At the tensor unit the right crossing is determined by `ρ_ X` and `λ_ X`. -/
  unit_right {g : G} {X : C} (hx : γ.component k C g X) :
    (cross hx (𝟙_ C)).hom ≫ η (act C g) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv
  /-- At the tensor unit the left crossing is determined by `λ_ Y` and `ρ_ Y`. -/
  unit_left (Y : C) :
    (cross (g := 1) (X := 𝟙_ C) (γ.component k C 1).prop_unit Y).hom ≫
      (oneIso G C).hom.app Y ▷ (𝟙_ C) = (λ_ Y).hom ≫ (ρ_ Y).inv

attribute [reassoc] CrossedBraiding.naturality_left CrossedBraiding.naturality_right
  CrossedBraiding.hexagon_forward CrossedBraiding.hexagon_reverse CrossedBraiding.equivariance

end CatLib
