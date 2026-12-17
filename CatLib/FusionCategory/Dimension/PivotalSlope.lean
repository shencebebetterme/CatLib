/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:30:44 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CanonicalFourthDual
public import CatLib.TensorCategory.Pivotal.Trace
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # The slope of a pivotal fusion category

Compare the canonical fourth-dual isomorphism with the square of the pivot.
The trace characterization of the former identifies the resulting tensor
automorphism on each simple with the ratio of its two pivotal dimensions.
This gives the slope used by Lin, Wang and Zheng in Theorem 1.1 of
*Pivotal and spherical structures on fusion categories*.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- The square of a pivot preserves the composite tensor comparison on the fourth dual. -/
theorem PivotalStructure.fourthSquare_tensor {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] (p : PivotalStructure C) :
    FourthDualTensorCompatible (SphericalCover.fourthSquare p.iso) := by
  intro X Y
  simp only [SphericalCover.fourthSquare_hom, p.tensor X Y, Functor.map_comp]
  rw [Category.assoc, ← Category.assoc (doubleDualTensor X Y).hom,
    ← doubleDualTensor_natural, Category.assoc,
    ← Category.assoc (p.iso.hom.app X ⊗ₘ p.iso.hom.app Y), tensorHom_comp_tensorHom]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] (p : PivotalStructure C)

/-- The slope automorphism compares the canonical fourth dual with the square
of the chosen pivot, via `canonicalFourthDual k ≪≫ (fourthSquare p.iso).symm`. -/
def pivotalSlopeAut : TensorIdentityAut C := by
  let δ := canonicalFourthDual (C := C) k
  let q := SphericalCover.fourthSquare p.iso
  let s := δ ≪≫ q.symm
  refine ⟨⟨s⟩, show s.hom.IsMonoidal from ?_⟩
  constructor
  · change 𝟙 _ ≫ (δ.hom.app (𝟙_ C) ≫ q.inv.app (𝟙_ C)) = 𝟙 _
    have e : δ.hom.app (𝟙_ C) = q.hom.app (𝟙_ C) := by
      rw [canonicalFourthDual_unit, SphericalCover.fourthSquare_hom, pivotal_unit_component]
    rw [e, q.hom_inv_id_app, Category.id_comp]
  · intro X Y
    change 𝟙 _ ≫ (δ.hom.app (X ⊗ Y) ≫ q.inv.app (X ⊗ Y)) =
      ((δ.hom.app X ≫ q.inv.app X) ⊗ₘ (δ.hom.app Y ≫ q.inv.app Y)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply (cancel_mono (q.hom.app (X ⊗ Y))).mp
    rw [Category.assoc, q.inv_hom_id_app, Category.comp_id, p.fourthSquare_tensor X Y,
      canonicalFourthDual_tensor k X Y, ← Category.assoc _ (_ ⊗ₘ _), tensorHom_comp_tensorHom]
    simp only [q, δ, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Inserting the slope before the pivot replaces the dimension of `X` by
the dimension of `Xᘁ`, even for nonsimple `X`. -/
theorem pivotalSlopeAut_trace (X : C) :
    quantumDimension k ((pivotalSlopeAut k p).app X ≫ p.iso.hom.app X) =
      pivotalDimension k p (Xᘁ : C) := by
  let F := doubleDual C
  let δ := canonicalFourthDual (C := C) k
  let q := SphericalCover.fourthSquare p.iso
  have e : q.inv.app X ≫ p.iso.hom.app X = F.map (p.iso.inv.app X) := by
    apply (cancel_epi (q.hom.app X)).mp
    rw [q.hom_inv_id_app_assoc, SphericalCover.fourthSquare_hom, Category.assoc,
      ← F.map_comp, p.iso.hom_inv_id_app]
    exact (Category.comp_id _).symm.trans (p.iso.hom.app X ≫= (F.map_id X).symm)
  change quantumDimension k ((δ.hom.app X ≫ q.inv.app X) ≫ p.iso.hom.app X) =
    quantumDimension k (p.iso.hom.app (Xᘁ : C))
  rw [Category.assoc, e, pivotal_dual_component p (Iso.ext (pivotal_unit_component p))]
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (canonicalFourthDual_trace k (p.iso.inv.app X)).symm

/-- The slope of a simple object is the ratio `d(iᘁ) / d(i)` of its two dimensions. -/
def pivotalSlope (i : SimpleClass C) : k :=
  pivotalDimension k p (i.repᘁ : C) / pivotalDimension k p i.rep

/-- The slope automorphism acts on a simple representative by its dimension ratio. -/
theorem pivotalSlopeAut_scalar (i : SimpleClass C) :
    ((pivotalSlopeAut k p).simpleScalar k i : k) = pivotalSlope k p i := by
  apply (eq_div_iff (show pivotalDimension k p i.rep ≠ 0 from
    simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep))).mpr
  rw [← pivotalSlopeAut_trace, TensorIdentityAut.simpleScalar_spec k _ i,
    Linear.smul_comp, Category.id_comp]
  exact (map_smul (quantumDimensionLinear k i.rep) _ (p.iso.hom.app i.rep)).symm

theorem pivotalSlopeAut_app (i : SimpleClass C) :
    (pivotalSlopeAut k p).app i.rep = pivotalSlope k p i • 𝟙 i.rep := by
  rw [TensorIdentityAut.simpleScalar_spec k _ i, pivotalSlopeAut_scalar]

/-- A nonzero channel `l ⟶ i ⊗ j` forces `s(l) = s(i) * s(j)`. -/
theorem pivotalSlope_tensor (i j l : SimpleClass C)
    {f : l.rep ⟶ i.rep ⊗ j.rep} (hf : f ≠ 0) :
    pivotalSlope k p l = pivotalSlope k p i * pivotalSlope k p j := by
  simp only [← pivotalSlopeAut_scalar, TensorIdentityAut.simpleScalar_tensor k _ i j l hf,
    Units.val_mul]

end CatLib
