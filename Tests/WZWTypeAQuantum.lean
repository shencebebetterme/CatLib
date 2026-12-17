/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:24:53 +08:00
-/
import CatLib.Models.WZW.Alcove

noncomputable section
open CatLib CatLib.WZW CategoryTheory

example : Model (.A 3) 5 := Model.quantumA 3 5

example (n k : ℕ) [NeZero n] : ModularTensorCategory ℂ (Model.quantumA n k).C :=
  (Model.quantumA n k).modular

#print axioms TypeA.exterior_probe
#print axioms TypeA.selector_shift
#print axioms TypeA.vector_difference
#print axioms TypeA.vector_retracts
#print axioms TypeA.closed
#print axioms Model.quantumA
#print axioms Model.quantumA_sMatrix
