/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:33:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Statements
public import CatLib.FusionCategory.Finiteness.Braidings
public import CatLib.FusionCategory.Sphericalization.BalancedComparison

/-! # Pivotal and positive-root forms of Frobenius divisibility

The normalized comparison need not be a pivot. Its square and the square
of a pivot are both monoidal fourth-dual comparisons. Their ratio belongs
to the finite group of tensor automorphisms of the identity. This proves
the root-of-unity step of §1.3 of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter SphericalCover BalancedCover
set_option backward.isDefEq.respectTransparency false

section Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Squaring a pivot gives a monoidal comparison `X ≅ Xᘁᘁᘁᘁ`. -/
theorem pivotal_fourthSquare (p : PivotalStructure C) :
    FourthDualTensorCompatible (fourthSquare p.iso) := by
  intro X Y
  rw [fourthSquare_hom, fourthSquare_hom, fourthSquare_hom, p.tensor,
    Functor.map_comp, Category.assoc, ← Category.assoc (doubleDualTensor X Y).hom,
    ← doubleDualTensor_natural, Category.assoc, ← Category.assoc (p.iso.hom.app X ⊗ₘ _),
    tensorHom_comp_tensorHom]

/-- The discrepancy between two monoidal fourth-dual comparisons is a
tensor automorphism of the identity. -/
def fourthRatio (a b : 𝟭 C ≅ doubleDual C ⋙ doubleDual C)
    (ha : FourthDualTensorCompatible a) (hb : FourthDualTensorCompatible b)
    (unit : a.hom.app (𝟙_ C) = b.hom.app (𝟙_ C)) : TensorIdentityAut C := by
  let s := a ≪≫ b.symm
  refine ⟨Aut.of s, show s.hom.IsMonoidal from ?_⟩
  constructor
  · change 𝟙 _ ≫ (a.hom.app (𝟙_ C) ≫ b.inv.app (𝟙_ C)) = 𝟙 _
    rw [unit, b.hom_inv_id_app, Category.id_comp]
  · intro X Y
    change 𝟙 _ ≫ (a.hom.app (X ⊗ Y) ≫ b.inv.app (X ⊗ Y)) =
      ((a.hom.app X ≫ b.inv.app X) ⊗ₘ (a.hom.app Y ≫ b.inv.app Y)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply (cancel_mono (b.hom.app (X ⊗ Y))).mp
    rw [Category.assoc, b.inv_hom_id_app, Category.comp_id, ha, hb,
      ← Category.assoc _ (b.hom.app X ⊗ₘ b.hom.app Y),
      tensorHom_comp_tensorHom]
    simp

end Monoidal

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)

/-- A simple component of a tensor automorphism is torsion. -/
theorem tensorAut_scalar_torsion (s : TensorIdentityAut C) (X : C) [Simple X] (z : ℂ)
    (hz : s.app X = z • 𝟙 X) : ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  let := finite_tensorIdentityAut ℂ C
  have pow (n : ℕ) : (s ^ n).app X = z ^ n • 𝟙 X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, TensorIdentityAut.mul_app, ih, hz, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, smul_smul, pow_succ]
  refine ⟨orderOf s, orderOf_pos s, smul_left_injective ℂ (id_nonzero X) ?_⟩
  dsimp only
  rw [← pow, pow_orderOf_eq_one, TensorIdentityAut.one_app, one_smul]

variable [Fintype (SimpleClass C)]

/-- For every simple `X`, the ratio of the positive square root of its
squared norm to `dₚ(X)` is a root of unity, even for a nonspherical pivot. -/
theorem pivotal_ratio_torsion (X : C) [Simple X] :
    ∃ n : ℕ, 0 < n ∧
      (quantumDimension ℂ ((comparison (C := C)).hom.app X) / pivotalDimension ℂ p X) ^ n = 1 := by
  let a := comparison (C := C)
  let b := p.iso
  have hu : (fourthSquare a).hom.app (𝟙_ C) = (fourthSquare b).hom.app (𝟙_ C) := by
    rw [fourthSquare_hom, fourthSquare_hom, show a.hom.app (𝟙_ C) = b.hom.app (𝟙_ C) from
      comparison_unit.trans (pivotal_unit_component p).symm]
  let s := fourthRatio (fourthSquare a) (fourthSquare b) fourthDual_monoidal
    (pivotal_fourthSquare p) hu
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id ℂ (show X ⟶ X from a.hom.app X ≫ b.inv.app X)
  have h : z • b.hom.app X = a.hom.app X := by
    simpa [Linear.smul_comp] using hz =≫ b.hom.app X
  have hdim : quantumDimension ℂ (a.hom.app X) = z * pivotalDimension ℂ p X :=
    (congrArg (quantumDimensionLinear ℂ X) h.symm).trans ((quantumDimensionLinear ℂ X).map_smul _ _)
  have hs : s.app X = z ^ 2 • 𝟙 X := by
    change (fourthSquare a).hom.app X ≫ (fourthSquare b).inv.app X = _
    rw [fourthSquare_hom, ← h, sq_scale, ← fourthSquare_hom, Linear.smul_comp,
      Iso.hom_inv_id_app]
    rfl
  obtain ⟨n, hn, he⟩ := tensorAut_scalar_torsion s X _ hs
  refine ⟨2 * n, Nat.mul_pos (by decide) hn, ?_⟩
  have ne : pivotalDimension ℂ p X ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := X) (p.iso.app X)
  rw [hdim, mul_div_cancel_right₀ _ ne, pow_mul, he]

/-- Intrinsic divisibility gives the positive-root form `D / |X|`. -/
theorem Divisibility.root (h : Divisibility C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (X : C) [Simple X] :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / quantumDimension ℂ ((comparison (C := C)).hom.app X)) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have hx := h s X (comparison.app X)
  rw [squaredNorm_of_balanced ℂ (balanced_simple X)] at hx
  rw [div_pow]
  exact hx

/-- The pivotal assertion of Theorem 1.1 follows from its intrinsic assertion. -/
theorem Divisibility.pivotal (h : Divisibility C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (X : C) [Simple X] :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / pivotalDimension ℂ p X) := by
  obtain ⟨n, hn, he⟩ := pivotal_ratio_torsion p X
  have hi : IsIntegral ℤ (quantumDimension ℂ ((comparison (C := C)).hom.app X) / pivotalDimension ℂ p X) :=
    IsIntegral.of_pow hn (he.symm ▸ (isIntegral_one : IsIntegral ℤ (1 : ℂ)))
  have ne : quantumDimension ℂ ((comparison (C := C)).hom.app X) ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := X) (comparison.app X)
  simpa only [div_mul_div_cancel₀ ne] using (h.root s X).mul hi

end CatLib.Frobenius
