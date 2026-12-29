/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:41:25 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HighestWeight.SimpleTensor
import Mathlib.Analysis.Complex.Polynomial.Basic

open CatLib.QuantumGroup CatLib.ModuleRep Hopf
open scoped TensorProduct

variable {I V W : Type*} [Fintype I] (D : Datum ℂ I) (hD : D.IsFiniteType)
  (hq : ¬ IsOfFinOrder D.q) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : U D →ₐ[ℂ] Module.End ℂ V) (σ : U D →ₐ[ℂ] Module.End ℂ W)

include hq in
example [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hρ : D.IsTypeOneModule (Action ρ)) (hσ : D.IsTypeOneModule (Action σ)) :
    rootCharacter D (tensorRep ρ σ) = rootCharacter D ρ * rootCharacter D σ :=
  rootCharacter_tensorRep hq hρ hσ

include hD hq in
example {x y : I → ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ), (∀ j, 0 ≤ z j) ∧
      (∃ f : (highestSimple D x ⊗[ℂ] highestSimple D y) ≃ₗ[ℂ]
          ((j : Fin n) → highestSimple D (z j)),
        IsRepHom (A := U D) (tensorRep (Algebra.lsmul ℂ ℂ (highestSimple D x))
          (Algebra.lsmul ℂ ℂ (highestSimple D y)))
          (Algebra.lsmul ℂ ℂ ((j : Fin n) → highestSimple D (z j))) f.toLinearMap) ∧
      D.weylCharacter x * D.weylCharacter y = ∑ j, D.weylCharacter (z j) :=
  exists_tensorRep_highestSimple_equiv two_ne_zero hD hq hx hy
