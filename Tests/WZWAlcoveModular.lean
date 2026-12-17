/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:09:42 +08:00
-/
import CatLib.Modular.WZW.AlcoveModular

/-! # Modularity under the first-wall condition in types A and C -/

open CatLib CatLib.WZW CategoryTheory
open scoped Classical
noncomputable section
variable {t : DynkinType} {k n : ℕ} {hk : 1 ≤ k}

example : IsUnit (Matrix.of fun a b : Weight t k =>
    (t.longestAction k).dimension a * b.actualCharacter a) :=
  (t.longestAction k).alcoveHopf_isUnit

example {hn : 1 ≤ n} (hz : (DynkinType.A n hn).FirstWallVanishing k hk) :
    ModularTensorCategory ℂ
      (((DynkinType.A n hn).longestAction k).survivingClosed_A hk hz).Supported :=
  DynkinType.modular_A hz

example {hn : 2 ≤ n} (hz : (DynkinType.C n hn).FirstWallVanishing k hk) :
    ModularTensorCategory ℂ
      (((DynkinType.C n hn).longestAction k).survivingClosed_C hk hz).Supported :=
  DynkinType.modular_C hz

#print axioms DynkinType.LongestAction.SurvivingClosed.alcove_sMatrix
#print axioms DynkinType.modular_A
#print axioms DynkinType.modular_C
#print axioms DynkinType.modular_zero
