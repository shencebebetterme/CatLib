/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:21:08 +08:00
-/
import CatLib.FusionCategory.Center.FPDimension

open CategoryTheory CatLib
attribute [local instance] FusionCenter.centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (C : Type*) [Category* C] [FusionCategory k C]

example : letI := FusionCategory.center k C
    fusionGlobalFPDim (C := Center C) k = fusionGlobalFPDim (C := C) k ^ 2 :=
  FusionCenter.globalFPDim_center k

#print axioms CatLib.FusionCenter.globalFPDim_center
