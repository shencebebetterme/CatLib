/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:58:14 +08:00
-/
import CatLib.FusionCategory.Pointed.BraidedQuadratic

open CategoryTheory CatLib

noncomputable example (k C : Type*) [Field k] [IsAlgClosed k] [Category* C] [PointedFusionCategory k C]
    [BraidedCategory C] : letI := PointedBraiding.finiteUnits k C; PreMetricForm k (Skeleton C)ˣ :=
  PointedBraiding.fusionForm k C

#print axioms PointedBraiding.self_spec_of_iso
#print axioms PointedBraiding.fusionForm
