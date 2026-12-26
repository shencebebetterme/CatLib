/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.GroupTheory.AbelianTraceGeneral
public import CatLib.FusionCategory.Pointed.Braided.Transport
public import CatLib.Models.GradedVec.Scalar.CohomologousBraided
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section
/-! # The categories `Vec_G^(ω,c)` and quadratic forms -/

universe w v u v₁

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

/-- If an isomorphism `e` of groups carries the diagonal `g ↦ c g g` of one abelian 3-cocycle to
that of another, their categories of graded vector spaces are braided equivalent. -/
theorem isBraidedEquivalent_of_diag_eq {k : Type u} [Field k] {G : Type w} [CommGroup G]
    {H : Type v} [CommGroup H] (e : G ≃* H) {ζ : AbelianThreeCocycle.cocycles G kˣ}
    {ζ' : AbelianThreeCocycle.cocycles H kˣ} (hq : ∀ g, ζ'.1.2 (e g) (e g) = ζ.1.2 g g) :
    IsBraidedEquivalent k (VecG k (AbelianThreeCocycle.associator ζ))
      (VecG k (AbelianThreeCocycle.associator ζ')) := by
  obtain ⟨ψ, hω, hc⟩ :=
    (AbelianThreeCocycle.cochain_iff_diagonal ζ
      (AbelianThreeCocycle.pull e.toMonoidHom ζ')).mpr fun g => (hq g).symm
  obtain ⟨F, hB, hF, -⟩ := exists_isBraidedEquivalence_comap e ζ'
  exact (isBraidedEquivalent_of_cohomologous ψ hω hc).trans ⟨F, hB, hF⟩

end VecG

end CatLib.TensorCategory
