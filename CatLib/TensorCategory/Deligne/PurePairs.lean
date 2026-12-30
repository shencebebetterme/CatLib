/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:03:30 +08:00
-/
module
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import CatLib.CategoryTheory.Linear.TensorProduct
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.MatCompletion

/-! # Exterior pairs in the additive envelope

The pure-pair functor of Ce Shen's matrix fusion product already presents the linear
Deligne product before one imposes finiteness, semisimplicity or a tensor structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory
universe v

variable (k : Type*) [CommRing k] (C D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- The matrix Deligne model, with finite families of pure pairs as objects. -/
abbrev FusionProduct := Mat_ (LinearTensorProduct k C D)

/-- The singleton-family exterior product of linear categories. -/
abbrev purePairs : C × D ⥤ FusionProduct k C D :=
  LinearTensorProduct.exterior k C D ⋙ Mat_.embedding (LinearTensorProduct k C D)

/-- On pure pairs the only matrix entry is the tensor product of the two arrows. -/
theorem purePairs_map {Z Z' : C × D} (f : Z ⟶ Z') (i j : PUnit) :
    (purePairs k C D).map f i j = TensorProduct.tmul k f.1 f.2 := rfl

/-- Tensor products of Hom spaces and finite sums give a Deligne presentation. -/
theorem isDeligneProduct_purePairs (k : Type*) [Field k] (A B : Type*)
    [Category.{v} A] [Category.{v} B] [Preadditive A] [Preadditive B] [Linear k A] [Linear k B] :
    TensorCategory.IsDeligneProduct k (purePairs k A B) where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' :=
    ⟨TensorCategory.embeddingHomLinearEquiv k (LinearTensorProduct k A B) ⟨X,Y⟩ ⟨X',Y'⟩,
      fun _ _ => rfl⟩
  exists_biproduct M := by
    obtain ⟨n,a,b,hb,hM⟩ := TensorCategory.exists_bicone_embedding M
    exact ⟨n,fun i => (a i).left,fun i => (a i).right,b,hb,hM⟩

end CatLib.DeligneTensorProduct
