/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Basic.Complex.Basic

@[expose] public section
/-! # The complex line in the category of finite dimensional vector spaces -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- In the tensor square of `ℂ`, a pure tensor is a multiple of `1 ⊗ 1`. -/
theorem tmul_eq_smul_one_tmul_one (a b : ℂ) :
    a ⊗ₜ[ℂ] b = (a * b) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
  calc a ⊗ₜ[ℂ] b = (a • (1 : ℂ)) ⊗ₜ[ℂ] (b • (1 : ℂ)) := by simp
    _ = a • ((1 : ℂ) ⊗ₜ[ℂ] (b • (1 : ℂ))) := (TensorProduct.smul_tmul' a 1 (b • 1)).symm
    _ = a • b • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by rw [TensorProduct.tmul_smul]
    _ = (a * b) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := smul_smul a b _

/-- The exchange of the two factors of the tensor square of the complex line is the
identity. -/
theorem braiding_line_line :
    (β_ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)).hom =
      𝟙 (FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ) := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change y ⊗ₜ[ℂ] x = x ⊗ₜ[ℂ] y
  rw [tmul_eq_smul_one_tmul_one y x, tmul_eq_smul_one_tmul_one x y, mul_comm]

/-- On the tensor square of the complex line, the tensor square of a scalar of square `1` is
the identity. -/
theorem smul_id_tensorHom_comp_leftUnitor (c : ℂ) (hc : c * c = 1) :
    ((c • 𝟙 (FGModuleCat.of ℂ ℂ)) ⊗ₘ (c • 𝟙 (FGModuleCat.of ℂ ℂ))) ≫
        (λ_ (𝟙_ (FGModuleCat ℂ))).hom =
      (λ_ (𝟙_ (FGModuleCat ℂ))).hom ≫ 𝟙 (𝟙_ (FGModuleCat ℂ)) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, smul_smul, hc, one_smul, Category.id_comp,
    Category.id_comp, Category.comp_id]

end CatLib.TensorCategory
