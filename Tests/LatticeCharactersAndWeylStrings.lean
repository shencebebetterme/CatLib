/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:02:43 +08:00
-/
import CatLib.LinearAlgebra.LagrangianSum
import CatLib.ModularFunctor.TorusExtension
import CatLib.Modular.LatticeCharacter
import CatLib.Models.SlTwo.WeylString

open CatLib Module

example {k : Type*} [Field k] (q : kˣ) (h : (q : k) ≠ (q : k)⁻¹) (n : ℕ) :
    (Matrix.diagonal (SlTwo.weylStringWeight q n)).trace = 0 ↔ orderOf ((q : k)^2) ∣ n+1 := by
  rw [SlTwo.weylString_trace q h, quantumInteger_eq_zero_iff q h]

example (κ : ℝ) (h : κ ≠ 0) (μ : ℝ) :
    SlTwo.extendedQuantumDimension κ (-μ-2) = -SlTwo.extendedQuantumDimension κ μ := by
  simpa using (SlTwo.extendedQuantumDimension_affine κ μ h 0).2

example {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Finite ι]
    (b : Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V) (hn : B.Nondegenerate) (hs : B.IsSymm)
    (κ : ℝ) (α : B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    [Fintype ((B.dualSubmodule (Submodule.span ℤ (Set.range b))) ⧸ levelPeriods B _ κ)]
    (h : κ⁻¹ • (α : V) ∉ Submodule.span ℤ (Set.range b)) :
    ∑ y, levelPairingCharacter B hs _ κ α y = 0 := by
  classical
  simp [levelPairingCharacter_sum b B hn hs κ α, h]

example {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (B : LinearMap.BilinForm k V) (C : LinearMap.BilinForm k W)
    (S : Submodule k V) (T : Submodule k W) (hS : S.orthogonalBilin B = S)
    (hT : T.orthogonalBilin C = T) :
    (S.prod T).orthogonalBilin (sumPairing B C) = S.prod T := by
  rw [orthogonal_product, hS, hT]

#print axioms SlTwo.weylString_invariantSubspaces
#print axioms SlTwo.weylString_trace
#print axioms SlTwo.orderOf_weylParameter_sq
#print axioms SlTwo.fundamentalCharacter_eq_iff_affineOrbit
#print axioms SlTwo.extendedQuantumDimension_affine
#print axioms levelPairingCharacter_sum
#print axioms orthogonal_product
#print axioms exists_symplectic_reduction
#print axioms ModularFunctor.torus_lift_fourth
#print axioms ModularFunctor.no_splitting_of_torus_fourth_power
