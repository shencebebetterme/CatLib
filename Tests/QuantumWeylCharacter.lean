/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:38:50 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HighestWeight.WeylFiniteType
import CatLib.HopfAlgebra.Quantum.HighestWeight.VermaRadical

open CatLib.QuantumGroup

variable {I k : Type*} [Fintype I] [Field k] (D : Datum k I)
  (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q)

include hD in
example (x : I → ℤ) :
    D.weylAlternant D.rho * D.weylCharacter x = D.weylAlternant (x + D.rho) :=
  hD.weylAlternant_rho_mul_weylCharacter x

include hD hq

example [DecidableEq I] (x : I → ℤ) (hx : 0 ≤ x) :
    character D.rootLattice (SimpleModule D.rootLattice (D.weight x)) =
      AddMonoidAlgebra.mapDomain D.weight (D.weylCharacter x) :=
  character_simpleModule hD (D.generic_powers hq) hx

example [DecidableEq I] (x : I → ℤ) (hx : ∀ i, x i < 0) :
    IsSimpleModule D.rootLattice.AlgebraOf (VermaModule D.rootLattice (D.weight x)) :=
  isSimpleModule_vermaModule_of_neg hD (D.generic_powers hq) hx

example (x : I → ℤ) (hx : 0 ≤ x) :
    sSup {N : Submodule D.rootLattice.AlgebraOf (VermaModule D.rootLattice (D.weight x)) |
      N ≠ ⊤} =
      Submodule.span D.rootLattice.AlgebraOf (Set.range fun i : I =>
        D.rootLattice.lowering i ^ ((x i).toNat + 1) • vermaVac D.rootLattice (D.weight x)) :=
  sSup_eq_span_F_pow_smul_vermaVac hD (D.generic_powers hq) hx
