/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:10:38 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixFunctor
public import CatLib.CategoryTheory.Linear.TensorMap
public import CatLib.TensorCategory.Deligne.PurePairs
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Componentwise functors on the matrix model

Each pair of functors induces a functor between the corresponding
matrix products. Equivalences, tensor structures and braidings are
preserved, including between different morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [CommRing k] {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k C] [Linear k D]
    (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

/-- Apply the functors to each pure summand and each matrix entry. -/
abbrev matrixMap : FusionProduct k A B ⥤ FusionProduct k C D :=
  AdditiveEnvelope.map (LinearTensorProduct.map k F G)

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive A] [MonoidalPreadditive B]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear k A] [MonoidalLinear k B] [MonoidalLinear k C] [MonoidalLinear k D]
    [F.Monoidal] [G.Monoidal]

/-- The square relating pure pairs to the induced matrix functor commutes. -/
def matrixMapIso : purePairs k A B ⋙ matrixMap k F G ≅ F.prod G ⋙ purePairs k C D :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (LinearTensorProduct.exterior k A B)
      (AdditiveEnvelope.singletonSquare (LinearTensorProduct.map k F G)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (LinearTensorProduct.exteriorMapIso k F G)
      (Mat_.embedding (LinearTensorProduct k C D)) ≪≫
    Functor.associator _ _ _

instance : (matrixMapIso k F G).hom.IsMonoidal := by
  simp only [matrixMapIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

variable {k}

/-- A linear tensor equivalence on each factor induces one on the product. -/
theorem tensorCongr (h : TensorCategory.IsTensorEquivalent k A C)
    (g : TensorCategory.IsTensorEquivalent k B D) :
    TensorCategory.IsTensorEquivalent k (FusionProduct k A B) (FusionProduct k C D) := by
  obtain ⟨e,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff k A C).mp h
  obtain ⟨f,n,b,r⟩ := (TensorCategory.isTensorEquivalent_iff k B D).mp g
  let H := matrixMap k e.functor f.functor
  exact (TensorCategory.isTensorEquivalent_iff k _ _).mpr
    ⟨H.asEquivalence, inferInstanceAs H.Monoidal, inferInstanceAs H.Additive,
      inferInstanceAs (H.Linear k)⟩

variable [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]

/-- The componentwise braided equivalence is defined before choosing
a presentation by finite abelian categories. -/
def braidedProduct (e : LinearBraidedEquivalence k A C) (f : LinearBraidedEquivalence k B D) :
    LinearBraidedEquivalence k (FusionProduct k A B) (FusionProduct k C D) where
  equiv := (matrixMap k e.equiv.functor f.equiv.functor).asEquivalence
  braided := inferInstanceAs (matrixMap k e.equiv.functor f.equiv.functor).Braided
  additive := inferInstanceAs (matrixMap k e.equiv.functor f.equiv.functor).Additive
  linear := inferInstanceAs ((matrixMap k e.equiv.functor f.equiv.functor).Linear k)

/-- Replacing the factors by braided-equivalent categories preserves the product. -/
theorem braidedCongr (h : TensorCategory.IsBraidedEquivalent k A C)
    (g : TensorCategory.IsBraidedEquivalent k B D) :
    TensorCategory.IsBraidedEquivalent k (FusionProduct k A B) (FusionProduct k C D) := by
  obtain ⟨e⟩ := (TensorCategory.isBraidedEquivalent_iff_nonempty k A C).mp h
  obtain ⟨f⟩ := (TensorCategory.isBraidedEquivalent_iff_nonempty k B D).mp g
  exact (TensorCategory.isBraidedEquivalent_iff_nonempty k _ _).mpr ⟨braidedProduct e f⟩

end CatLib.DeligneTensorProduct
