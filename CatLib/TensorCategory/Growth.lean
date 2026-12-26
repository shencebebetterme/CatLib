/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:27:50 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Module.HopfBimoduleObject
public import CatLib.TensorCategory.Classification

/-! # Composition length and quasi-tensor functors

EGNO 9.11.3 bounds growth in a possibly infinite tensor category by dimensions
in a finite target. Exactness and faithfulness ensure that each simple quotient
still contributes at least one. No monoidal coherence is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]

namespace FiniteTensorCategory
variable {D : Type*} [Category* D] [FiniteTensorCategory k D]

/-- Object FP dimensions in a finite tensor category are nonnegative. -/
theorem fpDim_nonneg (X : D) : 0 ≤ fpDim k X := by
  let := SimpleClass.fintype k D
  rw [fpDim_eq_dimensionCharacter]
  exact GrothendieckRing.fpDim_of_nonneg k X

/-- The tensor unit embeds in the tensor square with the right dual of any nonzero
object. In particular the FP dimension of that object is at least one. -/
theorem one_le_fpDim_of_nonzero {X : D} (nz : ¬ IsZero X) : 1 ≤ fpDim k X := by
  have := RingCategory.simpleUnit (C := D) k
  obtain ⟨_,_⟩ := coevaluation_mono_evaluation_epi X (Xᘁ : D)
    (mt (IsZero.iff_id_eq_zero X).mpr nz)
  let f := η_ X (Xᘁ : D)
  have ex : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have eq := fpDim_shortExact k _ ex
  change fpDim k (X ⊗ (Xᘁ : D)) = fpDim k (𝟙_ D) + fpDim k (cokernel f) at eq
  rw [fpDim_tensor, fpDim_rightDual, fpDim_unit] at eq
  nlinarith [fpDim_nonneg k X, fpDim_nonneg k (cokernel f)]

end FiniteTensorCategory

namespace QuasiTensorStructure
open FiniteTensorCategory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Linear k C]
    [MonoidalCategory C] [FiniteTensorCategory k D] {F : C ⥤ D} [F.Additive]
    (q : QuasiTensorStructure k F)

include q

/-- A composition series in the source is bounded by the FP dimension of its image. -/
theorem length_le_fpDim_image {X : C} (s : ObjectCompositionSeries X) :
    (s.length : ℝ) ≤ fpDim k (F.obj X) := by
  let := q.faithful
  induction s with
  | @zero X h => simpa [ObjectCompositionSeries.length, ObjectCompositionSeries.factors] using fpDim_nonneg k (F.obj X)
  | snoc S ex simple prev ih =>
    have nz : ¬ IsZero (F.obj S.X₃) := by
      intro h
      apply id_nonzero S.X₃
      apply F.map_injective
      rw [F.map_id, F.map_zero]
      exact h.eq_of_src _ _
    have sum := fpDim_shortExact k _ (q.exactSeq S ex)
    change fpDim k (F.obj S.X₂) = fpDim k (F.obj S.X₁) + fpDim k (F.obj S.X₃) at sum
    have len : (ObjectCompositionSeries.snoc S ex simple prev).length = prev.length + 1 := by
      simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]
    rw [len, Nat.cast_add_one, sum]
    exact add_le_add ih (one_le_fpDim_of_nonzero k nz)

/-- The exact bound in the book, also valid for the zero object. -/
theorem length_tensorPower_le (X : C) (n : ℕ) (s : ObjectCompositionSeries (tensorPowerObject X n)) :
    (s.length : ℝ) ≤ fpDim k (F.obj X) ^ n := by
  have dim (m : ℕ) : fpDim k (F.obj (tensorPowerObject X m)) = fpDim k (F.obj X) ^ m := by
    induction m with
    | zero => exact (fpDim_iso k q.unitIso.symm).trans (by simp)
    | succ m ih =>
      have step : fpDim k (F.obj (X ⊗ tensorPowerObject X m)) =
          fpDim k (F.obj X ⊗ F.obj (tensorPowerObject X m)) :=
        fpDim_iso k (q.tensorIso.app (X,tensorPowerObject X m)).symm
      rw [tensorPowerObject, step, fpDim_tensor, ih, pow_succ']
  exact (q.length_le_fpDim_image k s).trans_eq (dim n)

/-- A quasi-tensor functor into a finite tensor category gives subexponential growth
in EGNO's sense. The maximum makes the chosen base positive also for the zero object. -/
theorem subexponentialGrowth : HasSubexponentialGrowth C := by
  intro X
  refine ⟨max 1 (fpDim k (F.obj X)), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun n s => ?_⟩
  exact (q.length_tensorPower_le k X n s).trans
    (pow_le_pow_left₀ (fpDim_nonneg k _) (le_max_right ..) n)

end QuasiTensorStructure
end CatLib
