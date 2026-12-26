/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import Mathlib.CategoryTheory.Functor.Currying
public import CatLib.CategoryTheory.Linear.Exact

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Whiskering

/-! # The universal property of the Deligne tensor product

EGNO 1.11.1 describes the product of two locally finite abelian categories by
precomposition with their exterior tensor bifunctor. The universal property below
makes sense for any two linear abelian categories. It quantifies over abelian
targets of specified object and morphism universes, without imposing finiteness on them.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CatLib

universe vA uA

variable (k : Type*) [Field k]
variable (C D : Type*) [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]

/-- A right exact linear functor preserves finite colimits and is linear on morphisms.
Preservation of finite biproducts supplies additivity. -/
def rightExactLinear (C D : Type*) [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D] : ObjectProperty (C ⥤ D) :=
  fun F ↦ rightExactFunctor C D F ∧ F.Linear k

/-- The category of right exact linear functors and all their natural transformations. -/
abbrev RightExactLinearFunctor := (rightExactLinear k C D).FullSubcategory

variable (A : Type*) [Category* A] [Abelian A] [Linear k A]

/-- A bifunctor is right exact and linear separately, on both sorts of slices obtained
by fixing an object in the other category. -/
def rightExactBilinear : ObjectProperty (C × D ⥤ A) :=
  fun F ↦ (∀ Y : D, rightExactLinear k C A (Prod.sectL C Y ⋙ F)) ∧
          (∀ X : C, rightExactLinear k D A (Prod.sectR X D ⋙ F))

/-- Bilinear right exact bifunctors with natural transformations on pairs of objects. -/
abbrev RightExactBilinearFunctor := (rightExactBilinear k C D A).FullSubcategory

variable {C D} {P : Type*} [Category* P] [Abelian P] [Linear k P]

/-- Right exactness implies additivity on abelian categories, so the
preadditive formulation adds no hypothesis here. -/
theorem rightExactLinear_iff {F : C ⥤ D} :
    rightExactLinear k C D F ↔ IsRightExactLinear k F :=
  ⟨fun h => ⟨rightExactFunctor_le_additiveFunctor _ _ _ h.1, h.2, h.1⟩,
    fun h => ⟨h.2.2, h.2.1⟩⟩

/-- Currying preserves both right exactness and linearity in each variable. -/
theorem rightExactBilinear_iff {F : C × D ⥤ A} :
    rightExactBilinear k C D A F ↔ IsRightExactBilinear k (curry.obj F) :=
  ⟨fun h => ⟨fun X => (rightExactLinear_iff k).mp (h.2 X),
      fun Y => (rightExactLinear_iff k).mp (h.1 Y)⟩,
    fun h => ⟨fun Y => (rightExactLinear_iff k).mpr (h.2 Y),
      fun X => (rightExactLinear_iff k).mpr (h.1 X)⟩⟩

/-- A composition of two right exact linear functors is again right exact and linear. -/
theorem rightExactLinear_comp {F : C ⥤ P} {G : P ⥤ A}
    (hF : rightExactLinear k C P F) (hG : rightExactLinear k P A G) :
    rightExactLinear k C A (F ⋙ G) := by
  exact (rightExactLinear_iff k).mpr
    (((rightExactLinear_iff k).mp hF).comp ((rightExactLinear_iff k).mp hG))

/-- Restriction along the exterior product `T`. On morphisms this is whiskering
a natural transformation with `T`, so the universal property sees all transformations. -/
def deligneRestriction (T : RightExactBilinearFunctor k C D P) :
    RightExactLinearFunctor k P A ⥤ RightExactBilinearFunctor k C D A :=
  (rightExactBilinear k C D A).lift
    ((rightExactLinear k P A).ι ⋙ (whiskeringLeft _ _ _).obj T.obj) (fun F ↦
      ⟨fun Y ↦ rightExactLinear_comp k A (F := Prod.sectL C Y ⋙ T.obj) (G := F.obj) (T.property.1 Y) F.property,
       fun X ↦ rightExactLinear_comp k A (F := Prod.sectR X D ⋙ T.obj) (G := F.obj) (T.property.2 X) F.property⟩)

/-- Definition 1.11.1. A specified abelian category `P` and exterior product `T` realize
the Deligne tensor product if actual precomposition by `T` is an equivalence for every
linear abelian target `A` in the chosen universe pair. -/
structure DeligneTensorProduct (C D P : Type*) [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P] where
  /-- The exterior tensor bifunctor is right exact and linear in both variables. -/
  tensor : RightExactBilinearFunctor k C D P
  /-- Restriction to exterior products is fully faithful and essentially surjective. -/
  universal (A : Type uA) [Category.{vA} A] [Abelian A] [Linear k A] :
    (deligneRestriction k A tensor).IsEquivalence

namespace DeligneTensorProduct

variable {k} {A : Type uA} [Category.{vA} A] [Abelian A] [Linear k A]
variable (T : DeligneTensorProduct.{vA,uA} k C D P)

attribute [local instance] universal

/-- The equivalence identifying functors out of the tensor product with bifunctors. -/
def equivalence : RightExactLinearFunctor k P A ≌ RightExactBilinearFunctor k C D A :=
  (deligneRestriction k A T.tensor).asEquivalence

/-- Extend a right exact bilinear `F` to a right exact linear functor defined on `P`. -/
def lift (F : RightExactBilinearFunctor k C D A) : RightExactLinearFunctor k P A :=
  T.equivalence.inverse.obj F

/-- Restricting the extension along the exterior tensor product recovers `F`. -/
def liftIso (F : RightExactBilinearFunctor k C D A) :
    T.tensor.obj ⋙ (T.lift F).obj ≅ F.obj :=
  (rightExactBilinear k C D A).ι.mapIso (T.equivalence.counitIso.app F)

/-- Any proposed extension `G` together with its comparison to `F` is isomorphic
to the chosen extension. The comparison determines this isomorphism by full faithfulness. -/
def isoLift (F : RightExactBilinearFunctor k C D A) (G : RightExactLinearFunctor k P A)
    (e : (deligneRestriction k A T.tensor).obj G ≅ F) : G ≅ T.lift F :=
  T.equivalence.fullyFaithfulFunctor.preimageIso (e ≪≫ (T.equivalence.counitIso.app F).symm)

/-- Every natural transformation on exterior products extends uniquely to the two
given functors `G` and `H` on the Deligne product. -/
theorem existsUnique_natTrans {G H : RightExactLinearFunctor k P A}
    (α : T.tensor.obj ⋙ G.obj ⟶ T.tensor.obj ⋙ H.obj) :
    ∃! β : G.obj ⟶ H.obj, whiskerLeft T.tensor.obj β = α := by
  let R := deligneRestriction k A T.tensor
  let a : R.obj G ⟶ R.obj H := ObjectProperty.homMk α
  let b := T.equivalence.fullyFaithfulFunctor.preimage a
  have hb : R.map b = a := T.equivalence.fullyFaithfulFunctor.map_preimage a
  refine ⟨b.hom, ?_, ?_⟩
  · ext X
    exact congrArg (fun f : R.obj G ⟶ R.obj H ↦ f.hom.app X) hb
  intro β hβ
  have hc : R.map (ObjectProperty.homMk β : G ⟶ H) = a := ObjectProperty.hom_ext _ hβ
  exact congrArg InducedCategory.Hom.hom (T.equivalence.fullyFaithfulFunctor.map_injective
    (hc.trans hb.symm))

/-- Isomorphic restrictions give isomorphic right exact functors on the tensor product. -/
def isoOfRestriction (G H : RightExactLinearFunctor k P A)
    (e : T.tensor.obj ⋙ G.obj ≅ T.tensor.obj ⋙ H.obj) : G.obj ≅ H.obj :=
  (rightExactLinear k P A).ι.mapIso
    (T.equivalence.fullyFaithfulFunctor.preimageIso (ObjectProperty.isoMk _ e))

section Uniqueness

variable {B E : Type uA} [Category.{vA} B] [Category.{vA} E] [Abelian B] [Abelian E]
  [Linear k B] [Linear k E]
variable (S : DeligneTensorProduct.{vA,uA} k C D B) (U : DeligneTensorProduct.{vA,uA} k C D E)

/-- Comparing two tensor products in both directions and then restricting to exterior
products identifies the composite with the identity. -/
def comparisonCompositeIso :
    (S.lift U.tensor).obj ⋙ (U.lift S.tensor).obj ≅ 𝟭 B := by
  let F := S.lift U.tensor
  let G := U.lift S.tensor
  let H : RightExactLinearFunctor k B B :=
    ⟨F.obj ⋙ G.obj, rightExactLinear_comp k B F.property G.property⟩
  let I : RightExactLinearFunctor k B B :=
    ⟨𝟭 B, inferInstanceAs (PreservesFiniteColimits (𝟭 B)), inferInstance⟩
  apply S.isoOfRestriction H I
  exact isoWhiskerRight (S.liftIso U.tensor) G.obj ≪≫ U.liftIso S.tensor

/-- EGNO 1.11.2(ii). Two Deligne tensor products are equivalent. The comparison functor
extends the exterior bifunctor of the second product along that of the first. -/
def comparison : B ≌ E :=
  CategoryTheory.Equivalence.mk (S.lift U.tensor).obj (U.lift S.tensor).obj
    (S.comparisonCompositeIso U).symm (U.comparisonCompositeIso S)

/-- The comparison equivalence takes exterior products to exterior products. -/
def comparisonTensorIso : S.tensor.obj ⋙ (S.comparison U).functor ≅ U.tensor.obj :=
  S.liftIso U.tensor

end Uniqueness

end DeligneTensorProduct

end CatLib
