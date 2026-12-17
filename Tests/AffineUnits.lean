/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:02:21 +08:00
-/
import CatLib.AlgebraicGeometry.UnitsTangent

/-! # Clients of the affine unit group for associative algebras -/

noncomputable section
open CatLib TrivSqZeroExt
open scoped TensorProduct

variable (k : Type*) [Field k] (E : Type*) [Ring E] [Algebra k E] [Module.Finite k E]

example : Algebra.FiniteType k (UnitsAlgebra k E) := UnitsAlgebra.finiteType k E
example : Algebra.FormallySmooth k (UnitsAlgebra k E) := UnitsAlgebra.formallySmooth k E
example : IsDomain (UnitsAlgebra k E) := UnitsAlgebra.isDomain k E

example (S : Type*) [CommRing S] [Algebra k S] :
    (UnitsAlgebra k E →ₐ[k] S) ≃ (S ⊗[k] E)ˣ := UnitsAlgebra.pointsEquiv k E S

example (a : E) : (fstHom k k k).comp (UnitsAlgebra.tangent k a) = UnitsAlgebra.identity k E :=
  UnitsAlgebra.fst_tangent k a

example (l : E →ₗ[k] k) :
    ∃ b c : UnitsAlgebra k E,
      (∀ u : Eˣ, UnitsAlgebra.specialize k u b = l u.val ∧
        UnitsAlgebra.specialize k u c = l u.inv) ∧
      ∀ a : E, (UnitsAlgebra.tangent k a b).snd = l a ∧
        (UnitsAlgebra.tangent k a c).snd = l (-a) := by
  obtain ⟨b,c,h,d⟩ := UnitsAlgebra.exists_functions k l
  exact ⟨b,c,fun u => by simpa using h (UnitsAlgebra.specialize k u),d⟩

/-- Noncommutative example with `E = Mat₂(k)`. -/
example : (UnitsAlgebra k (Matrix (Fin 2) (Fin 2) k) →ₐ[k] k) ≃ (Matrix (Fin 2) (Fin 2) k)ˣ :=
  UnitsAlgebra.equiv k _

#print axioms UnitsAlgebra.pointsEquiv
#print axioms UnitsAlgebra.point_comp
#print axioms UnitsAlgebra.equiv
#print axioms UnitsAlgebra.isDomain
#print axioms UnitsAlgebra.finitePresentation
#print axioms UnitsAlgebra.formallySmooth
#print axioms UnitsAlgebra.tangentEquiv
#print axioms UnitsAlgebra.exists_functions
