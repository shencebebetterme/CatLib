/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:53:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicField
public import CatLib.FusionCategory.Dimension.SphericalPerronField

/-! # Field membership for dimensions of the intrinsic sphericalization -/
@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open SphericalCover (uniform signedRepIso signScalar uniform_component)
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] forgetMonoidal
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every spherical dimension in the cover differs by a sign from the dimension
of a chosen lift. -/
theorem signedDimension_mem (K : Subfield ℂ)
    (hd : ∀ i : SimpleClass C, quantumDimension ℂ (lift C i.rep).1.hom ∈ K) (i : SimpleClass (Cover C)) :
    pivotalDimension ℂ (coverPivotal C) i.rep ∈ K := by
  let P := coverPivotal C
  let j := comparison (C := C)
  let : Abelian (SphericalCover (SphericalCover.fourthSquare j)) := abelian C
  obtain ⟨⟨b,l⟩, rfl⟩ := (simpleClasses C).surjective i
  have eq : pivotalDimension ℂ P ((simpleClasses C) (b,l)).rep = pivotalDimension ℂ P (uniform j b l.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm
      (pivotalDimension_iso P (signedRepIso j b l))
  rw [eq, coverPivotal_dimension, uniform_component]
  change (FusionCenter.quantumDimensionLinear ℂ l.rep) (signScalar b • j.hom.app l.rep) ∈ K
  rw [map_smul]
  have base : (FusionCenter.quantumDimensionLinear ℂ l.rep) (j.hom.app l.rep) ∈ K := hd l
  cases b <;> simpa [signScalar] using base

/-- Every field containing the canonical lifted dimensions contains
the Frobenius–Perron global dimension downstairs. This uses the signed
simples upstairs and the central FP projector of the spherical cover. -/
theorem globalFPDim_mem_liftDimensionField (K : Subfield ℂ)
    (hd : ∀ i : SimpleClass C, quantumDimension ℂ (lift C i.rep).1.hom ∈ K) :
    (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K := by
  let : Finite (SimpleClass (Cover C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover C))
  let P := coverPivotal C
  have inK := globalFPDim_mem_sphericalDimensionField P (coverPivotal_spherical C) K (signedDimension_mem C K hd)
  rw [globalFPDim_twice C, Complex.ofReal_mul, Complex.ofReal_ofNat] at inK
  have two : (2 : ℂ) ∈ K := by exact_mod_cast natCast_mem K 2
  have div := K.div_mem inK two
  convert div using 1
  ring


theorem simpleDimension_dual (i : SimpleClass C) : simpleDimension C (fusionDualClass ℂ i) = simpleDimension C i := by
  let e : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
  have eq := quantumDimension_conjugate ℂ e _ _ ((comparison (C := C)).hom.naturality e.hom)
  change simpleDimension C (fusionDualClass ℂ i) = quantumDimension ℂ (comparison.hom.app (i.repᘁ : C)) at eq
  rw [eq, comparison_mate]
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (balanced_simple i.rep)).symm

end CatLib.IntrinsicSphericalization
