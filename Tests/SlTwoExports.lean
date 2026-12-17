/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:30:17 +08:00
-/
import CatLib.Models

/-! The models entry point exposes both realizations of SU(2)ₖ at every level. -/

open CatLib CatLib.SlTwo

noncomputable section

example (k : ℕ) : ModularTensorCategory ℂ (SU2 k) := inferInstance
example (k : ℕ) : UMTC (SU2.Hilbert k) := inferInstance

#check CatLib.SlTwo.orderOf_exp_parameter_sq
