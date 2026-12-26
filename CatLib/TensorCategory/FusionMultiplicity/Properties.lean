/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.FusionMultiplicity.
-/
module
public import CatLib.CategoryTheory.Semisimple.Fusion.Properties
public import CatLib.TensorCategory.FusionMultiplicity

@[expose] public section
open CatLib
/-! # Multiplicities of simple objects in a fusion category -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section LocallyFinite

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

end LocallyFinite

section Tensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

variable [AdmitsMultitensor k C] [HasSimpleBiproducts C]

/-- Frobenius reciprocity in a braided semisimple multitensor category, with a right dual `Y'`
of `Y`: `dim Hom(Z, X ⊗ Y) = dim Hom(X, Z ⊗ Y')` for `X` simple. -/
theorem finrank_hom_tensor_eq_finrank_hom_tensor_rightDual [BraidedCategory C] (X Y Y' Z : C)
    [Simple X] [ExactPairing Y Y'] : finrank k (Z ⟶ X ⊗ Y) = finrank k (X ⟶ Z ⊗ Y') :=
  letI := BraidedCategory.exactPairing_swap Y Y'
  finrank_hom_tensor_eq_finrank_hom_tensor_dual k X Y Y' Z

omit [IsAlgClosed k] [AdmitsMultitensor k C] [HasSimpleBiproducts C] in
/-- In a braided linear category, `dim Hom(Z, X ⊗ Y) = dim Hom(Z, Y ⊗ X)`. -/
theorem finrank_hom_tensor_comm [BraidedCategory C] (X Y Z : C) :
    finrank k (Z ⟶ X ⊗ Y) = finrank k (Z ⟶ Y ⊗ X) :=
  (Linear.homCongr k (Iso.refl Z) (β_ X Y)).finrank_eq

end Tensor

end CatLib.TensorCategory
