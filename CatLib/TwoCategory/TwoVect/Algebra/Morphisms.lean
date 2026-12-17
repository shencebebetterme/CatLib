/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:59:43 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Presentation

/-! # Strong algebra maps in 2Vect

A linear monoidal functor supplies the comparison on pure tensors.
The Deligne and line equivalences lift it uniquely to actual invertible
2-cells between the multiplication and unit 1-cells. The 2-cells between
strong maps are monoidal natural transformations on pure tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace LinearMonoidal.Map
variable {M N : LinearMonoidal k} (F : Map M N)

/-- The tensorator as a natural isomorphism of bifunctors. -/
def tensorator : F.hom.obj.prod F.hom.obj ⋙ MonoidalCategory.tensor N.base.carrier ≅
    MonoidalCategory.tensor M.base.carrier ⋙ F.hom.obj :=
  NatIso.ofComponents (fun p => Functor.Monoidal.μIso F.hom.obj p.1 p.2)
    (fun f => Functor.LaxMonoidal.μ_natural F.hom.obj f.1 f.2)

/-- The unit comparison as an isomorphism in the target category. -/
def unitor : 𝟙_ N.base.carrier ≅ F.hom.obj.obj (𝟙_ M.base.carrier) :=
  Functor.Monoidal.εIso F.hom.obj

end LinearMonoidal.Map

namespace AlgebraObject
variable {A B : AlgebraObject k}

/-- The tensorator on pairs, accounting for the comparison between the
Deligne tensor of two functors and their action on exterior pairs. -/
def mulOnPairs (F : LinearMonoidal.Map A.toMonoidal B.toMonoidal) :
    onPairs (TwoVect.tensorHom F.hom F.hom ≫ B.algebra.mul) ≅
      onPairs (A.algebra.mul ≫ F.hom) :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight
    (tensorHomIso F.hom F.hom) B.algebra.mul.obj ≪≫ F.tensorator)

/-- A strong algebra morphism. Its comparison 2-cells restrict to the
coherent binary and nullary maps of a single strong monoidal functor. -/
structure Map (A B : AlgebraObject k) where
  pure : LinearMonoidal.Map A.toMonoidal B.toMonoidal
  mulIso : TwoVect.tensorHom pure.hom pure.hom ≫ B.algebra.mul ≅ A.algebra.mul ≫ pure.hom
  unitIso : B.algebra.unit ≅ A.algebra.unit ≫ pure.hom
  mul_agrees : (tensorHomEquivalence A.base A.base B.base).functor.map mulIso.hom =
    (mulOnPairs pure).hom
  unit_agrees : (lineEquivalence B.base).functor.map unitIso.hom = pure.unitor.hom

namespace Map

/-- Lift the comparisons of a strong linear monoidal functor to the full
Deligne square and the category of all finite dimensional vector spaces. -/
def lift (F : LinearMonoidal.Map A.toMonoidal B.toMonoidal) : Map A B where
  pure := F
  mulIso := (tensorHomEquivalence A.base A.base B.base).functor.preimageIso (mulOnPairs F)
  unitIso := (lineEquivalence B.base).functor.preimageIso F.unitor
  mul_agrees := Functor.map_preimage _ _
  unit_agrees := Functor.map_preimage _ _

/-- Full faithfulness in each arity gives uniqueness of both comparisons. -/
theorem lift_pure (F : Map A B) : lift F.pure = F := by
  have mul : (lift F.pure).mulIso = F.mulIso := by
    apply Iso.ext
    apply (tensorHomEquivalence A.base A.base B.base).functor.map_injective
    exact (lift F.pure).mul_agrees.trans F.mul_agrees.symm
  have unit : (lift F.pure).unitIso = F.unitIso := by
    apply Iso.ext
    apply (lineEquivalence B.base).functor.map_injective
    exact (lift F.pure).unit_agrees.trans F.unit_agrees.symm
  cases F
  unfold lift at *
  congr 1

/-- There are no further choices of comparisons once the strong
monoidal functor has been fixed. -/
def equiv (A B : AlgebraObject k) : Map A B ≃ LinearMonoidal.Map A.toMonoidal B.toMonoidal where
  toFun := pure
  invFun := lift
  left_inv := lift_pure
  right_inv _ := rfl

/-- Monoidal natural transformations intertwine the comparisons on
exterior pairs and on the line. -/
instance (A B : AlgebraObject k) : Category (Map A B) :=
  inferInstanceAs (Category (InducedCategory _ (pure (A := A) (B := B))))

/-- Restriction to pairs is an equivalence of hom categories, including
all monoidal natural transformations, invertible or otherwise. -/
def homEquivalence (A B : AlgebraObject k) :
    Map A B ≌ LinearMonoidal.Map A.toMonoidal B.toMonoidal := by
  let U := inducedFunctor (pure (A := A) (B := B))
  letI : U.IsEquivalence := {
    full := (fullyFaithfulInducedFunctor _).full
    faithful := (fullyFaithfulInducedFunctor _).faithful
    essSurj := ⟨fun F => ⟨lift F, ⟨Iso.refl F⟩⟩⟩ }
  exact U.asEquivalence

end Map
end AlgebraObject
end CatLib.TwoCategory.TwoVect
