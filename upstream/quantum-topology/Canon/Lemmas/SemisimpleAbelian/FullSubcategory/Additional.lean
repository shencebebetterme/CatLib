/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.SemisimpleAbelian.FullSubcategory.
-/
module
/-
Full subcategories of semisimple categories that are stable under direct summands and
finite direct sums.
-/
public import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
public import Canon.Lemmas.SemisimpleAbelian.Fusion.Additional

@[expose] public section
/-! # Full subcategories of semisimple categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (K : ObjectProperty C)

variable [MonoidalCategory C] [K.IsMonoidal] [K.IsStableUnderRetracts]
  [K.IsClosedUnderFiniteProducts]

/-- A full subcategory of a fusion category that contains the unit object, is stable
under tensor products, retracts and finite direct sums, and is rigid, is a fusion
category. -/
theorem isFusion_fullSubcategory [h : IsFusion k C]
    (hrigid : Nonempty (RigidCategory K.FullSubcategory)) :
    IsFusion k K.FullSubcategory :=
  { toIsMultifusion := isMultifusion_fullSubcategory k K hrigid
    unit_end := bijective_algebraMap_end_fullSubcategory k K (𝟙_ K.FullSubcategory)
      h.unit_end }

end Tensor

end SemisimpleAbelian
