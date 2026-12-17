/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:02:33 +08:00
-/
module

public import CatLib.FusionCategory.Center.SubcategoryProjector
public import CatLib.FusionCategory.Dimension.CategoricalImage
public import CatLib.FusionCategory.Frobenius.LocalSymmetry

/-! # The Lagrange theorem for categorical global dimensions

Yu, arXiv:2001.00785, Theorem 3.1. Pull the subcategory back along
the forgetful functor of the spherical cover. The numerator and
denominator both double, so the transfer projector upstairs computes
the required quotient downstairs.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimpleClasses
section
variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

/-- The full preimage of a fusion subcategory along a tensor functor. -/
def tensorPreimage (S : ClosedSimpleClasses k D) (F : C ⥤ D)
    [F.Monoidal] [F.PreservesMonomorphisms] : ClosedSimpleClasses k C := by
  let := SimpleClass.fintype k D
  apply ofTensorClosed k (fun i => S.property (F.obj i.rep))
  · exact S.isTensor.of_iso ((Functor.Monoidal.εIso F) ≪≫
      F.mapIso (fusionUnitClassRepIso k).symm) S.isTensor.unit
  · intro i j l hi hj nz
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hf
    exact S.isTensor.of_mono (F.map f)
      (S.isTensor.of_iso (Functor.Monoidal.μIso F _ _) (S.isTensor.tensor hi hj))

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (S : ClosedSimpleClasses ℂ C)
open BalancedCover
open SphericalCover (fourthSquare)
open scoped CatLib.BalancedCover.Cover
attribute [local instance] forgetMonoidal
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Yu 3.1. The global dimension of the subcategory divides the ambient
global dimension in the ring of algebraic integers. -/
theorem globalIndex_isIntegral (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / S.categoricalDim) := by
  let := SimpleClass.fintype ℂ C
  let := FusionCategory.ofExisting ℂ (Cover C)
  let := SimpleClass.fintype ℂ (Cover C)
  let F := SphericalCover.forget (fourthSquare (comparison (C := C)))
  let := (forgetExact C).1
  let : F.PreservesMonomorphisms := inferInstanceAs
    (SphericalCover.forget (fourthSquare (comparison (C := C)))).PreservesMonomorphisms
  have h := (S.tensorPreimage F).pivotalIndex_isIntegral (coverPivotal C) (coverPivotal_spherical C)
  have eq : (S.tensorPreimage F).mem = fun i : SimpleClass (Cover C) => S.property i.rep.obj := rfl
  rw [eq, Frobenius.LocalChain.preimage_dimension S,
    globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) s] at h
  simpa only [mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)] using h

/-- The same divisibility without choosing double-dual identifications. -/
theorem categoricalIndex_isIntegral :
    IsIntegral ℤ ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim / S.categoricalDim) := by
  let := SimpleClass.fintype ℂ C
  rw [categoricalDim_top (simpleDoubleDualIso ℂ)]
  exact S.globalIndex_isIntegral _

/-- Both dimensions can be computed intrinsically in their respective categories. -/
theorem intrinsicIndex_isIntegral [Fintype (SimpleClass C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass S.Category, i.rep ≅ (doubleDual S.Category).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / categoricalDimOfIso ℂ t) := by
  rw [← S.categoricalDim_eq_intrinsic t]
  exact S.globalIndex_isIntegral s

end ClosedSimpleClasses

/-- The fully faithful functor formulation of global dimension divisibility. -/
theorem globalLagrange {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [F.Linear ℂ] (ff : F.FullyFaithful)
    (s : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep)
    (t : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / categoricalDimOfIso ℂ t) := by
  rw [← FusionImage.categoricalDim ℂ F ff t]
  exact (FusionImage.classes ℂ F ff).globalIndex_isIntegral s

end CatLib
