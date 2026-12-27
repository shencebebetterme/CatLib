/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:42:09 +08:00
-/
import CatLib.HopfAlgebra.Quantum.Yangian.Classification
import CatLib.HopfAlgebra.Quantum.Cartan.RootPairing
import CatLib.HopfAlgebra.Quantum.Presentation

open CatLib.QuantumGroup

variable {I : Type} [Fintype I]

example (D : Datum ℂ I) (h : D.IsFiniteType)
    (P : I → Polynomial ℂ) (hp : ∀ i, (P i).Monic) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (Yangian D.toCartanDatum 1) V)
      (_ : IsScalarTower ℂ (Yangian D.toCartanDatum 1) V),
      FiniteDimensional ℂ V ∧ IsSimpleModule (Yangian D.toCartanDatum 1) V ∧
        Yangian.HasDrinfeldPolynomials D.toCartanDatum 1 V P :=
  (Yangian.irreducible_classification D.toCartanDatum h).2.2 P hp

example (C : CartanDatum I) (h : C.IsFiniteType) (V W : Type)
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C 1) V]
    [IsScalarTower ℂ (Yangian C 1) V] [FiniteDimensional ℂ V] [IsSimpleModule (Yangian C 1) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian C 1) W]
    [IsScalarTower ℂ (Yangian C 1) W] [FiniteDimensional ℂ W] [IsSimpleModule (Yangian C 1) W]
    (P Q : I → Polynomial ℂ) (hp : Yangian.HasDrinfeldPolynomials C 1 V P)
    (hq : Yangian.HasDrinfeldPolynomials C 1 W Q) :
    P = Q ↔ Nonempty (V ≃ₗ[Yangian C 1] W) :=
  (Yangian.irreducible_classification C h).2.1 V W P Q hp hq
