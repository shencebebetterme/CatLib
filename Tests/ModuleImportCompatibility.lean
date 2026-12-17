/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:04:08 +08:00
-/
import CatLib.FusionCategory.Center.FiniteLength
import CatLib.FusionCategory.Center.AdjunctionMultiplicities
import CatLib.TensorCategory.Module.ModuleBraided

/-! # Compatibility of the original center and module imports -/

open CategoryTheory Limits CatLib

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [HasFiniteLimits A] [HasFiniteColimits A] [Abelian B] (F : A ⥤ B) [F.Additive]
    [F.ReflectsIsomorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

-- The underlying preadditive structure must agree for instance synthesis.
example (k : Type*) [Semiring k] [Linear k A] :
    letI := CategoryTheory.Center.abelianOfConservativeFunctor F
    Linear k A := by
  letI := CategoryTheory.Center.abelianOfConservativeFunctor F
  infer_instance

#check CatLib.FusionCenter.finiteLength_of_measure
#check CatLib.FusionCenter.finiteLength_of_faithful_exact
#check CatLib.FusionCenter.adjointHomLinearEquiv
#check CatLib.BraidingTwist
#check CatLib.ModuleInternalHom
#check CatLib.PreMetricForm
#check CatLib.RightModuleObject
