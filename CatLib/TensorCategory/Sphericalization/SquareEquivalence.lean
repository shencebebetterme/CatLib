/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:21:40 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.OrderTwoAction
public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Equivariant objects for the square-root action -/

@[expose] public section
noncomputable section
universe w
namespace CatLib.SphericalCover
open CategoryTheory MonoidalCategory FusionCenter CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoricalGroupAction.trivial
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : 𝟭 C ≅ doubleDual C)
local notation "P" => SphericalCover (fourthSquare p)

/-- The generator acts on a normalized lift by the involution comparing
it with the fixed natural lift. -/
def squareEquivariantIso (X : P) (g : CoverGroup.{w}) : X.obj ≅ X.obj :=
  if g = 1 then Iso.refl _ else
    ⟨involution p X, involution p X, involution_sq p X, involution_sq p X⟩

/-- Reading a normalized lift as an equivariant object leaves its carrier unchanged. -/
def squareFunctor : P ⥤ EquivariantObject CoverGroup.{w} C where
  obj X := {
    obj := X.obj
    u := squareEquivariantIso p X
    mul := fun g h => by
      change (squareEquivariantIso p X h).hom ≫ (squareEquivariantIso p X g).hom =
        𝟙 _ ≫ (squareEquivariantIso p X (g*h)).hom
      rcases eq_one_or_generator g with rfl | rfl <;> rcases eq_one_or_generator h with rfl | rfl <;>
        simp [squareEquivariantIso, involution_sq] }
  map {X Y} f := ⟨f.1, fun g => by
    change (squareEquivariantIso p X g).hom ≫ f.1 = f.1 ≫ (squareEquivariantIso p Y g).hom
    rcases eq_one_or_generator g with rfl | rfl
    · simp [squareEquivariantIso]
    · simpa [squareEquivariantIso] using ((hom_iff p f.1).mp f.2).symm⟩

@[simp] theorem squareFunctor_u_one (X : P) : (((squareFunctor.{w} (C := C) p).obj X).u (1 : CoverGroup.{w})).hom = 𝟙 X.obj := rfl
@[simp] theorem squareFunctor_u_generator (X : P) :
    (((squareFunctor.{w} p).obj X).u (generator.{w})).hom = involution p X := rfl

instance : (squareFunctor.{w} p).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨f.hom, (hom_iff p _).mpr ?_⟩, EquivariantObject.Hom.ext rfl⟩
    exact (f.comm (generator.{w})).symm

instance : (squareFunctor.{w} p).Faithful where
  map_injective h := Subtype.ext (congrArg EquivariantObject.Hom.hom h)

omit [MonoidalCategory C] [RightRigidCategory C] in
private theorem generator_sq (X : EquivariantObject CoverGroup.{w} C) :
    (X.u (generator.{w})).hom ≫ (X.u (generator.{w})).hom = 𝟙 X.obj := by
  have e := X.mul (generator.{w}) generator
  change (X.u (generator.{w})).hom ≫ (X.u (generator.{w})).hom = 𝟙 _ ≫ (X.u (generator * generator)).hom at e
  change _ = 𝟙 X.obj ≫ (X.u 1).hom at e
  rw [Category.id_comp, X.u_one] at e
  exact e

instance : (squareFunctor.{w} p).EssSurj where
  mem_essImage X := by
    let A := ofInvolution p X.obj (X.u (generator.{w})).hom (generator_sq X)
    refine ⟨A, ⟨EquivariantObject.isoMk (Iso.refl _) ?_⟩⟩
    intro g
    change (((squareFunctor.{w} p).obj A).u g).hom ≫ 𝟙 _ = 𝟙 _ ≫ (X.u g).hom
    rcases eq_one_or_generator g with rfl | rfl
    · rw [Category.id_comp, X.u_one, squareFunctor_u_one]
      exact Category.id_comp _
    · simp [A]

instance : (squareFunctor.{w} p).IsEquivalence where

/-- The equivalence between normalized lifts and equivariant objects for the cyclic action. -/
def squareEquivalence : P ≌ EquivariantObject CoverGroup.{w} C := (squareFunctor.{w} p).asEquivalence

/-- The comparison respects the underlying-object functors definitionally. -/
def squareForgetIso : squareFunctor.{w} p ⋙ EquivariantObject.forget CoverGroup.{w} C ≅ forget (fourthSquare p) :=
  Iso.refl _

end CatLib.SphericalCover
