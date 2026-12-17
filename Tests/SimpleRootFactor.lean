/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:56:04 +08:00
-/
import CatLib.HopfAlgebra.Quantum.SimpleRootFactor

/-! # Simple-root operators on specialized representations -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open WeightModule CategoryTheory
open scoped TensorProduct
noncomputable section
variable {k ι : Type} [Field k] {D : Datum k ι}
  (X Y : WeightModule D) (i : ι) (z : X.obj.V ⊗[k] Y.obj.V)

example (n : ℕ) (h : quantumFactorial (D.param i) n = 0) :
    RootSeries.coefficient D i n = 0 := by rw [RootSeries.coefficient, h, mul_zero]

example : (simpleRootFactor X Y i).symm (simpleRootFactor X Y i z) = z :=
  LinearEquiv.symm_apply_apply _ _

example : ((simpleRootFactor X Y i).toLinearMap - 1) ^ (RootSeries.bound X Y i + 1) = 0 :=
  RootSeries.unipotent X Y i _ (RootSeries.coefficient_zero i)

example {X' Y' : WeightModule D} (f : X ⟶ X') (g : Y ⟶ Y') :
    TensorProduct.map f.val.hom.hom g.val.hom.hom (simpleRootFactor X Y i z) =
      simpleRootFactor X' Y' i (TensorProduct.map f.val.hom.hom g.val.hom.hom z) :=
  simpleRootFactor_naturality X Y i f g z

example [CharZero k] (a : ι → ℤ) :
    (X.p.tensor Y.p).proj a (simpleRootFactor X Y i z) =
      simpleRootFactor X Y i ((X.p.tensor Y.p).proj a z) :=
  simpleRootFactor_proj X Y i a z

example {a : ι → ℤ} {x : X.obj.V} (hx : Highest D X.obj a x) (y : Y.obj.V) :
    simpleRootFactor X Y i (x ⊗ₜ[k] y) = x ⊗ₜ[k] y :=
  simpleRootFactor_highest X Y i hx y

#print axioms WeightModule.simpleRootFactor
#print axioms WeightModule.simpleRootFactor_naturality
#print axioms WeightModule.simpleRootFactor_tmul_short
#print axioms WeightModule.simpleRootFactor_symm_proj
