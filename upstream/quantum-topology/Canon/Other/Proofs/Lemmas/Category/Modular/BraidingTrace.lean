/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
public import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace

@[expose] public section
/-! # Traces of self-braidings -/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Linear

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- The trace of the self-braiding is the twist times the dimension. -/
theorem endScalar_catTrace_braiding (X : C) [HasScalarEnd_o k X] :
    endScalar k (catTrace (β_ X X).hom) = twistScalar k X * qdim k X := by
  rw [catTrace_tensor_eq, rightPartialTrace_braiding, endScalar_catTrace_twist]

/-- The double braiding on a product with scalar endomorphisms is its trace divided by the
dimension of the product. -/
theorem monodromy_eq_smul (X Y : C) [HasScalarEnd_o k (X ⊗ Y)] {c : k}
    (hd : qdim k (X ⊗ Y) ≠ 0) (h : hopfLinkScalar k X Y = c * qdim k (X ⊗ Y)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y) := by
  rw [← endScalar_eq_iff]
  refine mul_right_cancel₀ hd ?_
  rw [← h, hopfLinkScalar, ← catTrace_eq_smul_qdim, endScalar_smul_id]

end Linear

end Canon
