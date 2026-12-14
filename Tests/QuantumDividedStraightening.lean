import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening

/-! # Root strings and divided-power straightening -/

open CatLib CatLib.QuantumGroup Lusztig
noncomputable section
variable {k ι : Type*} [Field k] (D : Datum k ι)
variable {X : FiniteModuleRep k (Specialized D)} {μ : ι → ℤ} {x : X.V}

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

#print axioms dp_pos_one_mul_neg
#print axioms Highest.raise
#print axioms Highest.raise_divided
