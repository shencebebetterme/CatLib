/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:17:19 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorAlgebra

/-! # Ordered terms of the generic simple-root intertwiner

The index `r` counts powers carrying a toral component, while `t` counts
the remaining powers. Reversing the order on the twisted side allows
both coproducts to use the same Laurent monomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open TensorProduct Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "G" => generic D
local notation "V" => U (generic D)
local notation "R" => U (generic D) ⊗[Frac] U (generic D)
local notation "q₀" => Datum.param (generic D) i

def genericTerm (n : ℕ) : R :=
  WeightModule.RootSeries.coefficient G i n •
    (divided D .pos i n ⊗ₜ[Frac] divided D .neg i n)

def genericDelta (s : Half) (r t : ℕ) : R :=
  weight q₀ (-(r : ℤ) * t) •
    match s with
    | .pos => divided D .pos i r ⊗ₜ[Frac] (K G i ^ r * divided D .pos i t)
    | .neg => (Kinv G i ^ r * divided D .neg i t) ⊗ₜ[Frac] divided D .neg i r

def genericTwist (s : Half) (r t : ℕ) : R :=
  weight q₀ (-(r : ℤ) * t) •
    match s with
    | .pos => divided D .pos i r ⊗ₜ[Frac] (divided D .pos i t * Kinv G i ^ r)
    | .neg => (divided D .neg i t * K G i ^ r) ⊗ₜ[Frac] divided D .neg i r

end CatLib.QuantumGroup.Lusztig.RootFactor
