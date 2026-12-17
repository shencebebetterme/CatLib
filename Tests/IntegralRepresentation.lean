/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:47:06 +08:00
-/
import CatLib.HopfAlgebra.Quantum.IntegralRepresentation

/-! # Matrix columns after specialization of the free Laurent lattice -/

open CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
noncomputable section

variable {k ι : Type*} [Field k] (D : Datum k ι) (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
  (ρ : U (generic D) →ₐ[Frac] Module.End Frac (Ω → Frac))
  (hpow : ∀ (s : Half) i n (a : Ω), ∃ v : Ω → Coeff, ∀ b,
    ρ (divided D s i n) (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b))
  (hK : ∀ i (a : Ω), ∃ v : Ω → Coeff, ∀ b,
    ρ (K (generic D) i) (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b))
  (hKinv : ∀ i (a : Ω), ∃ v : Ω → Coeff, ∀ b,
    ρ (Kinv (generic D) i) (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b))

example (s : Half) (i : ι) (n : ℕ) (a b : Ω) :
    specializeRep D Ω ρ hpow hK hKinv (dp D s i n) (Pi.basisFun k Ω a) b =
      eval D.q ((hpow s i n a).choose b) :=
  specializeRep_apply D Ω ρ hpow hK hKinv (power D s i n) a _ (hpow s i n a).choose_spec b

#print axioms specializeRep
#print axioms specializeRep_apply
