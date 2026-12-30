/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.BraidedTensorProduct
public import CatLib.CategoryTheory.Linear.MatrixBraiding
public import CatLib.TensorCategory.Deligne.PurePairs
public import CatLib.TensorCategory.ProdBraided

/-! # Tensor structure on pure pairs

The exterior functor on pairs is monoidal by way of the singleton embedding.
Its tensorator is the singleton tensorator of the additive envelope, and it
respects the product braiding whenever the two input categories are braided.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] productBraiding

variable (k : Type*) [CommRing k] (C D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear k C] [MonoidalLinear k D]

/-- There is no nontrivial tensorator before adjoining finite direct sums. -/
theorem purePairs_μ (X Y : C × D) :
    μ (purePairs k C D) X Y =
      (AdditiveEnvelope.singletonTensorIso ((LinearTensorProduct.exterior k C D).obj X)
        ((LinearTensorProduct.exterior k C D).obj Y)).hom := by
  unfold purePairs
  rw [comp_μ]
  change _ ≫ (Mat_.embedding (LinearTensorProduct k C D)).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The pure-pair embedding respects componentwise braiding. -/
theorem isProdBraided_purePairs [BraidedCategory C] [BraidedCategory D] :
    TensorCategory.IsProdBraided (purePairs k C D) :=
  fun X X' Y Y' => Functor.LaxBraided.braided (F := purePairs k C D) (X,Y) (X',Y')

end CatLib.DeligneTensorProduct
