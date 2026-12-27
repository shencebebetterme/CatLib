/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:09:03 +08:00
-/
import CatLib.HopfAlgebra.Quantum.LatticeTriangular
import CatLib.HopfAlgebra.Quantum.RationalParameter
import CatLib.HopfAlgebra.Quantum.RootLatticeEquiv
import CatLib.HopfAlgebra.Quantum.WeightLattice

open CatLib.QuantumGroup TensorProduct

variable {I : Type*} [Fintype I] {H : Type*} [AddCommGroup H] [Module ℂ H]
  (C : CartanDatum I) (R : Realization C H)

local notation "D" => Datum.rationalFunction C ℚ
local notation "L" => R.rootDatum D
local notation "k" => RatFunc ℚ

example : ∃ B : R.InvariantForm, ∀ i (γ : R.weightLattice),
    (((L).pairing i γ : ℤ) : ℂ) = B.form (R.root i) γ.val :=
  ⟨R.nonempty_invariantForm.some, R.rootDatum_pairing_cast D _⟩

example (x : Algebra.adjoin k (Set.range (L).lowering))
    (y : Algebra.adjoin k (Set.range (L).toral)) (z : Algebra.adjoin k (Set.range (L).raising)) :
    (L).triangularEquiv ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (x : (L).AlgebraOf) * y * z :=
  (L).triangularEquiv_tmul x y z

example (x : Algebra.adjoin k (Set.range (D).rootLattice.lowering))
    (y : Algebra.adjoin k (Set.range (D).rootLattice.toral))
    (z : Algebra.adjoin k (Set.range (D).rootLattice.raising)) :
    (rootLatticeEquiv D).symm
        ((D).rootLattice.triangularEquiv ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (rootLatticeEquiv D).symm x * (rootLatticeEquiv D).symm y * (rootLatticeEquiv D).symm z := by
  rw [LatticeDatum.triangularEquiv_tmul, map_mul, map_mul]
