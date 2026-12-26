/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.SemisimpleAbelian.FullSubcategory.
-/
module
/-
Full subcategories of semisimple categories that are stable under direct summands and
finite direct sums.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion.Properties

@[expose] public section
open CatLib
/-! # Full subcategories of semisimple categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib.TensorCategory

universe w v u

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (K : ObjectProperty C)

variable [MonoidalCategory C] [K.IsMonoidal] [K.IsStableUnderRetracts]
  [K.IsClosedUnderFiniteProducts]

/-- A full subcategory of a fusion category that contains the unit object, is stable
under tensor products, retracts and finite direct sums, and is rigid, is a fusion
category. -/
theorem isFusion_fullSubcategory [h : AdmitsFusion k C]
    (hrigid : Nonempty (RigidCategory K.FullSubcategory)) :
    AdmitsFusion k K.FullSubcategory :=
  (isMultifusion_fullSubcategory k K hrigid).fusion
    (bijective_algebraMap_end_fullSubcategory k K (𝟙_ K.FullSubcategory)
      AdmitsTensor.unit_scalars)

end Tensor

end SemisimpleAbelian
