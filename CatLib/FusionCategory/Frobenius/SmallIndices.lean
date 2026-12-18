/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:51:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CosetIntersection
public import CatLib.FusionCategory.Frobenius.IndexExamples
public import CatLib.FusionCategory.Frobenius.InductionRestriction
public import CatLib.FusionCategory.Frobenius.LocalCoset

/-! # Component masses, double cosets and small indices

The two-sided quotient in Proposition 4.2 and the semisimple case of
Theorem 6.1 of Burciu and Palcoux, Hexagon 2612.02929. For the correspondence
with the earlier theorem numbers see the small-indices paper reader.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits

section
open MonoidalOpposite FusionCenter DeligneTensorProduct Local TwoSided
open scoped Classical CatLib.Frobenius.TwoSided
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
  ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The FP quotient in (4.1) is one normalized component mass for the
two-sided action. Its spectrum gives integrality and (3.7) together. -/
theorem doubleCoset_product_index {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C) (X : C) [Simple X] :
    IndexSpectrum (fusionGlobalFPDim (C := C) ℂ * fpMass (doubleCoset D E X) /
      (D.fpDim * E.fpDim)) := by
  let := SimpleClass.fintype ℂ (FusionProduct ℂ C Cᴹᵒᵖ)
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of X⟩
  let ss := IsMultifusionCategory.semisimple (C := C) (k := ℂ)
  obtain ⟨d,⟨hd,nd⟩,_⟩ := existsUnique_moduleFPDimension ℂ (irreducible C) ss
  let T : ClosedSimpleClasses ℂ C := ⊤
  have unit : d (𝟙_ C) ^ 2 = fusionGlobalFPDim (C := C) ℂ := by
    apply mul_left_cancel₀ T.fpDim_pos.ne'
    have e := product_fp T T
    unfold T at e ⊢
    rw [product_top,ClosedSimpleClasses.fpDim_top,← nd,ClosedSimpleClasses.fpDim_top] at e
    simp_rw [fp_translate hd,mul_pow] at e
    have total : fusionGlobalFPDim (C := C) ℂ =
        ∑ i : SimpleClass C, fusionFPDim ℂ i.rep ^ 2 :=
      fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))
    rw [← Finset.sum_mul,← total] at e
    rw [ClosedSimpleClasses.fpDim_top]
    exact e
  have h := normalizedMass_spectrum (product D E) hd (irreducible C) ss nd X
  rwa [fp_component D E X hd,unit,mul_comm (fpMass _)] at h

end

open MonObj RightModules

/-- The semisimple case of Theorem 6.1 needs only semisimplicity of the
two regular modules. The unital algebra map need not be monic. -/
theorem index_of_semisimple_regular {C : Type*} [Category* C] [FusionCategory ℂ C]
    {A B : C} [MonObj A] [MonObj B] (f : B ⟶ A) [IsMonHom f]
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (b : Module.finrank ℂ (𝟙_ C ⟶ B) = 1)
    (ha : IsFiniteSemisimple (regular A)) (hb : IsFiniteSemisimple (regular B)) :
    IndexSpectrum (fusionFPDim ℂ A / fusionFPDim ℂ B) := by
  let := simple_regular_of_finrank_one ℂ A ha a
  let := simple_regular_of_finrank_one ℂ B hb b
  exact RestrictionIndex.spectrum f

end CatLib.Frobenius
