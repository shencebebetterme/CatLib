/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Balancing
public import CatLib.TensorCategory.Ribbon.Balanced.PartialTrace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Traces of self-braidings -/

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Linear

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C] [RibbonStructure C]
  [HasScalarEnd k (𝟙_ C)]

/-- The trace of the self-braiding is the twist times the dimension. -/
theorem endScalar_catTrace_braiding (X : C) [HasScalarEnd k X] :
    endScalar k (ChosenPivotal.leftTrace (β_ X X).hom) = twistScalar k X * qdim k X := by
  rw [catTrace_tensor_eq, rightPartialTrace_braiding, endScalar_catTrace_twist]

/-- The double braiding on a product with scalar endomorphisms is its trace divided by the
dimension of the product. -/
theorem monodromy_eq_smul (X Y : C) [HasScalarEnd k (X ⊗ Y)] {c : k}
    (hd : qdim k (X ⊗ Y) ≠ 0) (h : hopfLinkScalar k X Y = c * qdim k (X ⊗ Y)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y) := by
  rw [← HasScalarEnd.endScalar_eq_iff]
  refine mul_right_cancel₀ hd ?_
  rw [← h, hopfLinkScalar, ← catTrace_eq_smul_qdim, HasScalarEnd.smul_id]

end Linear

end CatLib.FusionCategory
