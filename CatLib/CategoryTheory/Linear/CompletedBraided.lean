/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:28:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedFunctor
public import CatLib.CategoryTheory.Linear.MatrixSymmetry
public import CatLib.CategoryTheory.Linear.MonoidalEnvelope
public import CatLib.CategoryTheory.Monoidal.KaroubiInclusion
public import CatLib.CategoryTheory.Monoidal.KaroubiLinear
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided functors on the additive idempotent completion -/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type (v+1)} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [BraidedCategory C] [BraidedCategory D]
    [HasFiniteBiproducts D] (F : C ⥤ D) [F.Additive] [F.Braided]

/-- The braiding of the matrix extension is entrywise. Taking finite
biproducts is braided as the inverse to the singleton equivalence. -/
@[instance_reducible] def liftBraided : (Mat_.lift F).Braided := by
  letI e := (Mat_.equivalenceSelfOfHasFiniteBiproducts D).symm
  let : e.functor.Braided := (inferInstance : (Mat_.embedding D).Braided)
  let : (Mat_.lift (𝟭 D)).Braided := inverseBraided e
  exact inferInstanceAs (F.mapMat_ ⋙ Mat_.lift (𝟭 D)).Braided

/-- Extend a braided tensor functor to sums and idempotent summands. -/
@[instance_reducible] def completeBraided [IsIdempotentComplete D] : (complete F).Braided := by
  let := liftBraided F
  letI e := toKaroubiEquivalence D
  let : e.functor.Braided := (inferInstance : (toKaroubi D).Braided)
  let : e.inverse.Braided := inverseBraided e
  exact inferInstanceAs (((functorExtension₂ _ _).obj (Mat_.lift F)) ⋙ e.inverse).Braided

end CatLib.AdditiveEnvelope
