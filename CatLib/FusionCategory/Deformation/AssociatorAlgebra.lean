/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:27:01 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorVariety
public import Mathlib.RingTheory.FinitePresentation

/-! # A universal associator over a finitely presented algebra

For every algebra `S` over `R`, an `S`-valued associator is the same as a
homomorphism out of `R[F,G] / (coherence equations)`. The quotient retains
the infinitesimal information needed for deformations over dual numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open MvPolynomial

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (R : Type) [CommRing R]

/-- The scheme of associators uses the defining ideal itself, even if
the corresponding classical variety has a larger vanishing ideal. -/
abbrev AssociatorAlgebra := MvPolynomial (AssociatorCoordinate I M) R ⧸ N.associatorIdeal R

/-- The algebra representing recouplings is finitely presented over `R`. -/
theorem associatorAlgebra_finitePresentation : Algebra.FinitePresentation R (N.AssociatorAlgebra R) :=
  Algebra.FinitePresentation.quotient N.associatorIdeal_fg

/-- Both matrices of the generic associator are residue classes of indeterminates. -/
def universalAssociator : N.Recoupling (N.AssociatorAlgebra R) := by
  let q := Ideal.Quotient.mk (N.associatorIdeal R)
  apply N.recouplingOfSolution (q ∘ X)
  intro e
  rw [← N.map_associatorResidual]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self e))

@[simp] theorem universalAssociator_coordinates (i : AssociatorCoordinate I M) :
    (N.universalAssociator R).coordinates i = Ideal.Quotient.mk (N.associatorIdeal R) (X i) := by
  rw [universalAssociator,coordinates_recouplingOfSolution]
  rfl

variable {N} {S : Type} [CommRing S] [Algebra R S]

/-- Specialize at a concrete recoupling `A`. -/
def Recoupling.specialize (A : N.Recoupling S) : N.AssociatorAlgebra R →ₐ[R] S := by
  let φ := aeval (R := R) A.coordinates
  have h : N.associatorIdeal R ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact RingHom.mem_ker.mpr ((N.aeval_associatorPolynomial A.coordinates e).trans
      (A.residual_coordinates e))
  exact Ideal.Quotient.liftₐ _ φ fun _ hp => h hp

@[simp] theorem Recoupling.specialize_X (A : N.Recoupling S) (i : AssociatorCoordinate I M) :
    A.specialize R (Ideal.Quotient.mk (N.associatorIdeal R) (X i)) = A.coordinates i := by
  exact aeval_X (R := R) A.coordinates i

variable (N) (S)

/-- The functor of points is precisely `S ↦ N.Recoupling S`, including
the choices `S = R[ε]/(ε²)` and `S = R⟦t⟧`. -/
def associatorAlgebraEquiv : (N.AssociatorAlgebra R →ₐ[R] S) ≃ N.Recoupling S where
  toFun f := (N.universalAssociator R).map f.toRingHom
  invFun A := A.specialize R
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change (((N.universalAssociator R).map f.toRingHom).specialize R)
      (Ideal.Quotient.mk (N.associatorIdeal R) (X i)) = f (Ideal.Quotient.mk _ (X i))
    rw [Recoupling.specialize_X,Recoupling.coordinates_map,Function.comp_apply,
      universalAssociator_coordinates]
    rfl
  right_inv A := by
    have eq : ((N.universalAssociator R).map (A.specialize R).toRingHom).coordinates =
        A.coordinates := by
      funext i
      rw [Recoupling.coordinates_map,Function.comp_apply,universalAssociator_coordinates]
      exact A.specialize_X R i
    have inj : Function.Injective (Recoupling.coordinates (N := N) (R := S)) := by
      intro B C h
      have f : B.F = C.F := by
        funext a b c d x y
        exact congrFun h (false,a,b,c,d,x,y)
      have g : B.G = C.G := by
        funext a b c d x y
        exact congrFun h (true,a,b,c,d,x,y)
      cases B
      cases C
      congr
    exact inj eq

/-- Specializing the universal solution is natural in the test algebra. -/
theorem associatorAlgebraEquiv_comp {T : Type} [CommRing T] [Algebra R T]
    (f : N.AssociatorAlgebra R →ₐ[R] S) (g : S →ₐ[R] T) :
    N.associatorAlgebraEquiv R T (g.comp f) =
      (N.associatorAlgebraEquiv R S f).map g.toRingHom := rfl

end CatLib.FusionMultiplicity.Rules
