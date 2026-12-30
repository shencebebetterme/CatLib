/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:18:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionRing.Dimension.FPDimIntegrality

/-!
# Algebraic integrality of regular weights

Algebraic integer weights on the source simples give integral weighted
Hom sums. No exactness, linearity or tensor structure is needed on the
functor into the target category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Every object has algebraic integer dimension `FPdim(X)`. -/
theorem fusionFPDim_isIntegral (X : C) : IsIntegral ℤ (fusionFPDim k X) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_eq_basedRing]
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  exact B.toPositiveBasis.fpDim_integral u (B.isTransitive_of_unital u) _

variable [Fintype (SimpleClass C)]
    {B : Type*} [Category* B] [Preadditive B] [Linear k B] (F : C ⥤ B)

/-- Algebraic integrality allows arbitrary integral coefficients,
including indicator functions of subsets of the simple classes. -/
theorem weightedRegularHom_isIntegral (w : SimpleClass C → ℝ)
    (hw : ∀ i, IsIntegral ℤ (w i)) (Y : B) :
    IsIntegral ℤ (weightedRegularHom k F w Y) :=
  IsIntegral.sum _ fun i _ =>
    (hw i).mul ((fusionFPDim_isIntegral k i.rep).mul (isIntegral_natCast _))

/-- The sum `∑ᵢ FPdim(Xᵢ) * dim Hom(F(Xᵢ),Y)` is an algebraic integer. -/
theorem regularHomWeight_isIntegral (Y : B) :
    IsIntegral ℤ (regularHomWeight k F Y) := by
  simpa only [weightedRegularHom_one] using
    weightedRegularHom_isIntegral k F (fun _ => 1) (fun _ => isIntegral_one) Y

end CatLib
