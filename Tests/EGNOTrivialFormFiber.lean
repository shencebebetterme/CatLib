/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:08:13 +08:00
-/
import CatLib.FusionCategory.Pointed.TrivialFormFiber

open CatLib CategoryTheory
universe u v

variable (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type v) [Category.{u} C] [PointedFusionCategory k C] [BraidedCategory C]

example (h : letI := PointedBraiding.finiteUnits k C
             ∀ g, (PointedBraiding.fusionForm k C).q g = 1) :
    ∃ (F : C ⥤ FGModuleCat.{u} k) (_ : F.Additive) (_ : F.Braided) (_ : F.Linear k),
      IsTensorFunctor k F :=
  exists_braided_fiber_of_trivial_fusionForm k h

#print axioms PointedBraidedFusion.nonempty_arrow_of_trivial_form
#print axioms exists_braided_fiber_of_trivial_fusionForm
