/-
Copyright (c) 2026 shence.
Copyright 2026 Anthropic PBC. Apache-2.0.
Tensor product calculation adapted from quantum-topology 4934c65, Lean 4.35.
Authors: shence
Created: 2026-12-27 14:26:09 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Spherical.Positive

/-! # Matrix coefficients for a positive dagger

For equal-length morphisms out of a simple object the normalized matrix
coefficient is in the closed unit disk. It is on the boundary exactly when
the two morphisms span the same line.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory.MonoidalUnitaryStructure

open CategoryTheory MonoidalCategory
open scoped InnerProductSpace

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] [IsFusionCategory ℂ C]
    (U : MonoidalUnitaryStructure C)
    {S X Y : C} [Simple S]

omit [MonoidalPreadditive C] [RigidCategory C] [IsFusionCategory ℂ C] in
/-- Postcomposition by a unitary morphism preserves the inner product on a block. -/
theorem homInner_comp_unitary (f g : S ⟶ X) {T : X ⟶ Y} (hT : U.IsUnitaryHom T) :
    U.homInner (f ≫ T) (g ≫ T) = U.homInner f g := by
  rw [homInner, homInner, U.dagger_comp, Category.assoc, ← Category.assoc T,
    hT.1, Category.id_comp]

/-- Multiplicativity of the form on a fixed fusion channel. -/
theorem homInner_comp_tensorHom {A B : C} [Simple A] [Simple B]
    (e e' : S ⟶ A ⊗ B) (f f' : A ⟶ X) (g g' : B ⟶ Y) :
    U.homInner (e ≫ (f ⊗ₘ g)) (e' ≫ (f' ⊗ₘ g')) =
      U.homInner f f' * U.homInner g g' * U.homInner e e' := by
  refine HasScalarEnd.endScalar_eq_iff.2 ?_
  rw [U.dagger_comp, U.tensor_dagger, Category.assoc, tensorHom_comp_tensorHom_assoc,
    U.homInner_smul_id, U.homInner_smul_id, MonoidalCategory.tensorHom_def]
  simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul,
    U.homInner_smul_id, mul_comm]

/-- The coefficient of `g` along the line through `f`, measured in units of `f`. -/
def homCoefficient (f g : S ⟶ X) : ℂ := U.homInner f g / U.homInner f f

/-- Normalized coefficients multiply under tensor products of states. -/
theorem homCoefficient_tensorHom [Simple (𝟙_ C)] (f f' : 𝟙_ C ⟶ X) (g g' : 𝟙_ C ⟶ Y) :
    U.homCoefficient ((λ_ _).inv ≫ (f ⊗ₘ g)) ((λ_ _).inv ≫ (f' ⊗ₘ g')) =
      U.homCoefficient f f' * U.homCoefficient g g' := by
  have h : U.homInner (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).inv = 1 := by
    refine HasScalarEnd.endScalar_eq_iff.2 ?_
    have hd : U.dagger (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).inv := U.leftUnitor_unitary _
    rw [← hd, U.dagger_dagger, hd, Iso.inv_hom_id, one_smul]
  rw [homCoefficient, U.homInner_comp_tensorHom, U.homInner_comp_tensorHom, h,
    mul_one, mul_one, homCoefficient, homCoefficient, div_mul_div_comm]

variable (hU : U.IsPositiveDefinite)
include hU

theorem homCoefficient_self {f : S ⟶ X} (hf : f ≠ 0) : U.homCoefficient f f = 1 :=
  div_self fun h => (U.re_homInner_pos hU hf).ne' (congrArg Complex.re h)

/-- Cauchy–Schwarz with its equality case for two morphisms of the same length. -/
theorem norm_homCoefficient {f g : S ⟶ X} (hf : f ≠ 0) (he : U.homInner g g = U.homInner f f) :
    ‖U.homCoefficient f g‖ ≤ 1 ∧
      (‖U.homCoefficient f g‖ = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ g = c • f) := by
  let : NormedAddCommGroup (S ⟶ X) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU S X)
  let : InnerProductSpace ℂ (S ⟶ X) := InnerProductSpace.ofCore (U.homCore hU S X).toCore
  change ⟪g, g⟫_ℂ = ⟪f, f⟫_ℂ at he
  have hnorm : ‖g‖ = ‖f‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) g, he, ← norm_eq_sqrt_re_inner]
  have hg : g ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ norm_pos_iff.mpr hf)
  have hd : ‖⟪f, f⟫_ℂ‖ = ‖f‖ * ‖g‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
      hnorm, sq]
  change ‖⟪f, g⟫_ℂ / ⟪f, f⟫_ℂ‖ ≤ 1 ∧ (‖⟪f, g⟫_ℂ / ⟪f, f⟫_ℂ‖ = 1 ↔ _)
  rw [norm_div, hd, div_eq_one_iff_eq (by positivity : ‖f‖ * ‖g‖ ≠ 0)]
  exact ⟨div_le_one_of_le₀ (norm_inner_le_norm f g) (by positivity),
    norm_inner_eq_norm_iff hf hg⟩

end CatLib.FusionCategory.MonoidalUnitaryStructure
