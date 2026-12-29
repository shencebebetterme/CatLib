/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:44:14 +08:00
-/
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # Root strings and divided-power straightening -/

open CatLib CatLib.QuantumGroup Lusztig
noncomputable section
variable {k ι : Type*} [Field k] (D : Datum k ι)
variable {X : FiniteModuleRep k (Specialized D)} {μ : ι → ℤ} {x : X.V}

example (hx : HasWeight D X μ x) (i : ι) :
    X.ρ (specialize D (torusInv D i)) x = weight (D.param i) (-μ i) • x :=
  hx.inv D i

example (hx : Highest D X μ x) (i : ι) (n : ℕ) :
    X.ρ (dp D .pos i 1) (X.ρ (dp D .neg i (n+1)) x) =
      quantumInteger k (D.param i) (μ i - n) • X.ρ (dp D .neg i n) x :=
  hx.raise D i n

example (hx : Highest D X μ x) (i : ι) (n : ℕ) (h : μ i = n) :
    X.ρ (dp D .pos i 1) (X.ρ (dp D .neg i (n+1)) x) = 0 := by
  simp [hx.raise D, h, quantumInteger]

example (hx : Highest D X μ x) {i j : ι} (h : i ≠ j) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    X.ρ (dp D .pos i a) (X.ρ (dp D .neg j b) x) = 0 := by
  rw [← Module.End.mul_apply, ← map_mul, dp_cross D h, map_mul, Module.End.mul_apply,
    hx.killed i _ ha, map_zero]

example (hx : Highest D X μ x) (i : ι) (a : ℕ) :
    X.ρ (dp D .pos i a) (X.ρ (dp D .neg i a) x) =
      X.ρ (toralBinomial D i 0 a) x := by
  simpa using hx.dp_action D i (le_refl a)

example (hx : Highest D X μ x) (i : ι) (a b : ℕ) :
    X.ρ (dp D .pos i (b+a+1)) (X.ρ (dp D .neg i b) x) = 0 :=
  hx.dp_action_zero D i (by omega)

example (x : Specialized D) : x ∈ triangularSpan D := by
  rw [triangularSpan_eq_top]
  exact Submodule.mem_top

#print axioms dp_pos_one_mul_neg
#print axioms Highest.raise
#print axioms Highest.raise_divided
#print axioms genericBinomial_mem
#print axioms dp_straightening
#print axioms Highest.dp_action
#print axioms toralBinomial_mul_dp
#print axioms triangularSpan_eq_top
