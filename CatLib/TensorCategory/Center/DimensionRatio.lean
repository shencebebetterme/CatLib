/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:43:30 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Center.Dominance
public import CatLib.TensorCategory.DominantEquivalence

/-!
# Frobenius–Perron dimension and the center forgetful functor

We specialize the adjoint formula of EGNO 6.2.4 to the dominant functor
from the Drinfeld center. The dimension is that of the finite tensor
category, computed with projective covers.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd

open CategoryTheory MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]

/-- The forgetful functor out of the Drinfeld center is a tensor functor. -/
theorem forget_isTensorFunctor : IsTensorFunctor k (Center.forget C) where
  exactSeq _ h := h.map_of_exact _

variable {C} [IsAlgClosed k]

/-- Forgetting a half-braiding preserves FP dimension. -/
theorem fpDim_underlying (Z : Center C) :
    letI := finiteTensor k C
    fpDim k Z.1 = fpDim k Z := by
  let := finiteTensor k C
  let := forget_isTensorFunctor k C
  exact (IsTensorFunctor.toQuasiTensorStructure k (Center.forget C)).finiteFPDim_map k Z

/-- The induction of the unit measures the ratio of the two category dimensions.
This is the use of Corollary 7.13.11 in the proof of EGNO 7.16.6. -/
theorem fpDim_induction_unit_ratio {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) :
    letI := finiteTensor k C
    fpDim k (I.obj (𝟙_ C)) = globalFPDim k (Center C) / globalFPDim k C := by
  let := finiteTensor k C
  let := forget_isTensorFunctor k C
  let q := IsTensorFunctor.toQuasiTensorStructure k (Center.forget C)
  rw [q.rightAdjointDimension k (dominant_forget k) adj, fpDim_unit, mul_one]

end CatLib.CentralEnd
