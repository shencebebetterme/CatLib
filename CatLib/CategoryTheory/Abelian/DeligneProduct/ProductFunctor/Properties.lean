/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DeligneProduct.ProductFunctor.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor

@[expose] public section
/-! # The product functor of two braided functors with centralizing images -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal CategoryTheory.Limits TensorProduct

universe w v v₁ v₂ v₃ u₁ u₂ u₃ u₄ u₅

section Braided

variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- For a monoidal class `K` of objects of a braided monoidal category `C`, the tensor product
functor `(X, Y) ↦ X ⊗ Y` from the product of the full subcategories on `K` and on its
centralizer is braided for the direct product braiding. -/
theorem isProdBraided_tensor_centralizer (K : ObjectProperty C) [K.IsMonoidal] :
    IsProdBraided ((K.ι.prod (braidedCentralizer K).ι) ⋙ tensor C) :=
  isProdBraided_prod_comp_tensor K.ι (braidedCentralizer K).ι fun X Y =>
    (Y.property X.obj X.property).symm

end Braided

end CatLib.TensorCategory
