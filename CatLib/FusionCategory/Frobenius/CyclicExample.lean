/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:32:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExampleQuotients
public import CatLib.FusionCategory.Frobenius.CyclicExampleStabilization

/-! # Example 11.2, cyclic permutation of n copies of Rep(S₃)

The example is formalized on the integral fusion basis. The proofs of the
powers and generation statements use CatLib's based ring and finite table
API. The FP dimensions are the Perron eigenvalues of the fusion matrices.
This calculation does not construct associators for the crossed product
category. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- All the numerical conclusions, together with the support and generation
statements. The positions of the first and last copies are 0 and −1. -/
structure Conclusions (n : ℕ) [NeZero n] : Prop where
  fusion : ∀ {r} (e : Fin r ≃ Label n),
    (table e).Laws (e.symm (unit n)) (fun i => e.symm (dual (e i)))
  fp : ∀ {r} (e : Fin r ≃ Label n) (i : Fin r), (table e).fpDim i = (dim (e i) : ℝ)
  generates : ∀ {r} (e : Fin r ≃ Label n),
    (table e).Generates (e.symm (unit n)) (fun i => e.symm (dual (e i))) {e.symm (X n)}
  powers : ∀ {r} (e : Fin r ≃ Label n) (k : ℕ), k ≤ n →
    basis e (X n)^k = basis e (powerLabel n k)
  multiplicities : ∀ k ≤ n, ∀ z : Label n,
    W n k z = if z ∈ sector (initial n k) then 1 else 0
  stages : ∀ k ≤ n, D n k = sector (initial n k)
  stageDim : ∀ k ≤ n, mass (D n k) = 6^k
  strict : ∀ k < n, D n k ⊂ D n (k+1)
  terminal : D n n = adjoint (X n)
  stable : ∀ k, n ≤ k → D n k = adjoint (X n)
  neutral : adjoint (X n) = sector Finset.univ
  generatorDim : dim (X n) = 2
  first : localPart (X n) = sector {0}
  last : localPart (dual (X n)) = sector {-1}
  localDim : mass (localPart (X n)) = 6
  dualLocalDim : mass (localPart (dual (X n))) = 6
  adjointDim : mass (adjoint (X n)) = 6^n
  totalDim : mass (Set.univ : Set (Label n)) = n * 6^n
  outside : X n ∉ localPart (X n)
  restricted : ∀ {z}, z ∈ localPart (dual (X n)) →
    coeff (X n) (dual (X n)) z = if z = unit n then 1 else 0
  firstCoset : mass (coset (localPart (X n)) (X n)) = 6
  lastCoset : mass (coset (localPart (dual (X n))) (X n)) = 24
  firstNormalized : normalized (localPart (X n)) (X n) = 2
  lastNormalized : normalized (localPart (dual (X n))) (X n) = 1
  localQ : localQuotient (X n) = 3
  adjointQ : adjointQuotient (X n) = 6^(n-1) * localQuotient (X n)
  squareQ : (mass (localPart (X n)) : ℝ) / dim (X n)^2 = 3/2
  failure : ¬ IsIntegral ℤ ((mass (localPart (X n)) : ℝ) / dim (X n)^2)

/-- Example 11.2 at the level of fusion rules, for every n ≥ 2.
See also `two_factors` for the values 18, 3, and 72 when n = 2. -/
theorem example112 (n : ℕ) (hn : 2 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    Conclusions n := by
  let : NeZero n := ⟨by omega⟩
  exact ⟨laws,spectral,generates,basis_pow,W_eq,D_eq,D_mass,D_strict,D_final,D_stable,adjoint_X,dim_X,
    local_X,local_dual_X,local_mass,dual_local_mass,adjoint_mass,global_mass,X_outside hn,
    last_multiplicity hn,first_coset_mass,last_coset_mass hn,first_normalized,last_normalized hn,
    local_quotient,adjoint_quotient,squared_quotient,nonintegral_squared_quotient⟩


end CatLib.Frobenius.CyclicExample
