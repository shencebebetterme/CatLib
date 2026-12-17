/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:46:18 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Decomposition
public import CatLib.FusionCategory.RelativeProduct.Join
public import CatLib.TensorCategory.Module.RelativeDeligneTarget

/-! # The balanced universal property of a super-Witt product

For complementary factors `X,Y` of `Z` over super vector spaces, their
images `L,R` are braided equivalent to `X,Y` and their intersection is
braided equivalent to `sVec`. The functor `(m,n) ↦ m ⊗ n` on these
images realizes the relative Deligne product `L ⊠_{L ∩ R} R ≃ Z`.
Its balancing is the associator of `Z`. In particular every product
relation in the super-Witt group has a balanced categorical realization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace LinearBraidedEmbedding
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- A braided tensor embedding is a linear braided equivalence onto any
full monoidal subcategory whose objects are precisely its essential image. -/
def equivToImage (j : LinearBraidedEmbedding k C D) (P : ObjectProperty D) [P.IsMonoidal]
    (h : ∀ W, P W ↔ j.F.essImage W) : LinearBraidedEquivalence k C P.FullSubcategory := by
  let m := fun V => (h _).mpr (j.F.obj_mem_essImage V)
  let f := j.restrict P m
  letI : f.F.IsEquivalence := {
    full := f.ff.full
    faithful := f.ff.faithful
    essSurj := ⟨fun W => (j.restrict_essImage P m W).mpr ((h _).mp W.property)⟩ }
  exact { equiv := f.F.asEquivalence, braided := f.braided, additive := f.additive, linear := f.linear }

end LinearBraidedEmbedding

namespace SuperWitt.Product
universe u vT uT
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y Z : Model k} (p : Product X Y Z)
  [Fintype (SimpleClass Z.C)]

/-- The left factor with all its inherited structure is represented by its full image. -/
def leftEquivalence : LinearBraidedEquivalence k X.C p.L.Category :=
  p.left.equivToImage _ (FusionImage.property k p.left.F p.left.ff)

/-- The right factor with all its inherited structure is represented by its full image. -/
def rightEquivalence : LinearBraidedEquivalence k Y.C p.R.Category :=
  p.right.equivToImage _ (FusionImage.property k p.right.F p.right.ff)

/-- The balancing category is precisely the common symmetric center `sVec`. -/
def baseEquivalence : LinearBraidedEquivalence k (SVec k) (p.L ⊓ p.R).Category :=
  Z.base.toLinearBraidedEmbedding.equivToImage _ (fun W => by
    rw [p.intersection_eq_center, Z.transparent_eq]
    exact FusionImage.property k Z.base.F Z.base.ff W)

/-- Multiplication of the two embedded categories is the relative Deligne
product with target the actual ambient category `Z`. -/
def relativeProduct : RelativeDeligneTensorProduct.{vT,uT}
    (C := (p.L ⊓ p.R).Category) (M := p.L.Category) (N := p.R.Category) (P := Z.C) k := by
  let P := (p.L ⊔ p.R).property
  have h (W : Z.C) : P W := by
    change (p.L ⊔ p.R).property W
    rw [p.generate, ClosedSimpleClasses.property_top]
    trivial
  letI : P.ι.IsEquivalence := { essSurj := ⟨fun W => ⟨⟨W,h W⟩,⟨Iso.refl _⟩⟩⟩ }
  exact (p.L.relativeProduct p.R).ofTargetEquivalence P.ι

/-- On pairs this is the original ambient tensor product, without transport of objects. -/
@[simp] theorem relativeProduct_obj (m : p.L.Category) (n : p.R.Category) :
    p.relativeProduct.{u,vT,uT}.tensor.obj.toFunctor.obj (m,n) = m.obj ⊗ n.obj := rfl

attribute [local instance] productBraiding

/-- The universal balanced functor preserves the componentwise braiding,
since each object of the first image centralizes the second image. -/
@[instance_reducible] def relativeProductBraided :
    p.relativeProduct.{u,vT,uT}.tensor.obj.toFunctor.Braided := by
  refine FusionImage.pairBraided p.L.property.ι p.R.property.ι (fun m n => ?_)
  have h : p.L.centralizer.property n.obj := by rw [p.centralizer_eq]; exact n.property
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at h
  exact (h m.obj m.property).symm

/-- In terms of the original factors, multiplication agrees on objects and
morphisms with the tensor product of the two given braided embeddings. -/
theorem relativeProduct_exterior :
    p.leftEquivalence.equiv.functor.prod p.rightEquivalence.equiv.functor ⋙
      p.relativeProduct.{u,vT,uT}.tensor.obj.toFunctor = p.exterior.obj := rfl

end SuperWitt.Product
end CatLib
