/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:06:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Duals in the image of a semigroupal functor

Suppose `J : B ⥤ H` has a natural associative tensorator
`J(X) ⊗ J(Y) ≅ J(X ⊗ Y)` and `J(𝟙) ≅ 𝟙` as objects. The unique unit
comparison compatible with the tensorator makes `J` strong monoidal.
Transporting cups and caps then gives duals of every object of its
essential image when `B` is rigid. Full faithfulness is unnecessary.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §§2.2, 2.10.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemigroupalRigidity
open CategoryTheory MonoidalCategory

variable {B H : Type*} [Category* B] [Category* H] [MonoidalCategory B] [MonoidalCategory H]
    (J : B ⥤ H) (u : Nonempty (𝟙_ H ≅ J.obj (𝟙_ B)))
    (μ : ∀ X Y : B, J.obj X ⊗ J.obj Y ≅ J.obj (X ⊗ Y))
    (natural : ∀ {X Y X' Y' : B} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (J.map f ⊗ₘ J.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ J.map (f ⊗ₘ g))
    (associativity : ∀ X Y Z : B,
      (μ X Y).hom ▷ J.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ J.map (α_ X Y Z).hom =
        (α_ (J.obj X) (J.obj Y) (J.obj Z)).hom ≫ J.obj X ◁ (μ Y Z).hom ≫
          (μ X (Y ⊗ Z)).hom)

/-- The corrected unit and the original tensorator carry the exact pairing
`X ⊣ Y` to an exact pairing `J(X) ⊣ J(Y)`. -/
@[instance_reducible] def pairing (X Y : B) [ExactPairing X Y] :
    ExactPairing (J.obj X) (J.obj Y) := by
  letI : J.Monoidal :=
    (coreMonoidalOfAssociativity J (Classical.choice u) μ natural associativity).toMonoidal
  exact mapExactPairing J X Y

/-- A right dual of `J(X)` is the actual object `J(Xᘁ)`. -/
@[instance_reducible] def right (X : B) [HasRightDual X] : HasRightDual (J.obj X) where
  rightDual := J.obj Xᘁ
  exact := pairing J u μ natural associativity X Xᘁ

/-- A left dual of `J(X)` is the actual object `J(ᘁX)`. -/
@[instance_reducible] def left (X : B) [HasLeftDual X] : HasLeftDual (J.obj X) where
  leftDual := J.obj (ᘁX)
  exact := pairing J u μ natural associativity (ᘁX) X

/-- For an isomorphism `Y ≅ J(X)`, keep `J(Xᘁ)` as right dual and
conjugate the evaluation and coevaluation at the `Y`-leg. -/
@[instance_reducible] def rightOfIso {X : B} [HasRightDual X] {Y : H}
    (e : Y ≅ J.obj X) : HasRightDual Y where
  rightDual := J.obj Xᘁ
  exact := by
    letI := pairing J u μ natural associativity X Xᘁ
    exact exactPairingCongrLeft e

/-- An isomorphism `Y ≅ J(X)` gives the left dual `J(ᘁX)` of `Y`. -/
@[instance_reducible] def leftOfIso {X : B} [HasLeftDual X] {Y : H}
    (e : Y ≅ J.obj X) : HasLeftDual Y where
  leftDual := J.obj (ᘁX)
  exact := by
    letI := pairing J u μ natural associativity (ᘁX) X
    exact exactPairingCongrRight e

/-- If `B` is right rigid, every object in the essential image has a right dual. -/
@[instance_reducible] def rightOfMem [RightRigidCategory B] {Y : H} (h : J.essImage Y) :
    HasRightDual Y :=
  rightOfIso J u μ natural associativity h.getIso.symm

/-- If `B` is left rigid, every object in the essential image has a left dual. -/
@[instance_reducible] def leftOfMem [LeftRigidCategory B] {Y : H} (h : J.essImage Y) :
    HasLeftDual Y :=
  leftOfIso J u μ natural associativity h.getIso.symm

end CatLib.SemigroupalRigidity
