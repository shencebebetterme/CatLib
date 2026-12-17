/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:14:52 +08:00
-/
import CatLib.Modular.WZW.TypeFZero

/-! # The 26-dimensional simple and its zero weight space -/

open CatLib CatLib.WZW CatLib.WZW.TypeF CategoryTheory
noncomputable section
variable {k : ℕ} (hk : 1 ≤ k)

example : Simple (F4Short.module26 k) := inferInstance

example : (vector hk).alcoveModule ≅ F4Short.module26 k := vectorIso hk

example (x : (vector hk).alcoveModule.obj.V)
    (hx : (vector hk).alcoveModule.p.proj 0 x = x)
    (h₂ : zeroCoord hk 2 x = 0) (h₃ : zeroCoord hk 3 x = 0) : x = 0 :=
  zero_injective hk x hx h₂ h₃

#print axioms graph_connected
#print axioms graph_simple
#print axioms vectorIso
#print axioms zero_injective
