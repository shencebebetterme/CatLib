/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:52:19 +08:00
-/
import CatLib.Modular.WZW.Pairing

open CatLib.WZW

variable (t : DynkinType) (k : ℕ) [Fintype (t.realisation ℝ).idx]

example (w : (t.rootPairing ℝ).weylGroup) (x : Fin t.rank → ℝ) :
    t.levelForm.form ((t.weylEquiv w).val (Weight.vacuum t k).shifted) x =
      (t.rootPairing ℝ).toLinearMap
        (w • CatLib.LieTheory.weylVector (t.rootPairing ℝ) (t.base ℝ)) x :=
  t.weylEquiv_rho k w x

#print axioms DynkinType.weylEquiv_reflection
#print axioms DynkinType.weylEquiv_rho
