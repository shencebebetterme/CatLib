/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:31:36 +08:00
-/
import CatLib.FusionCategory.SuperWitt.OddLineAction
import CatLib.GroupTheory.PreMetricComplement

open CatLib CategoryTheory MonoidalCategory

example {k C : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [BraidedCategory C] (F : SVec k ⥤ C) [F.Braided] [F.Linear k] (Y : C) [Simple Y]
    (h : Centralizes (F.obj (SVec.oddLine k)) Y) : ¬ Nonempty (F.obj (SVec.oddLine k) ⊗ Y ≅ Y) :=
  SVec.oddLine_tensor_not_iso k F Y h

#print axioms SVec.drinfeldDimension_oddLine
#print axioms SVec.oddLine_tensor_not_iso
#print axioms PreMetricForm.exists_metric_complement
