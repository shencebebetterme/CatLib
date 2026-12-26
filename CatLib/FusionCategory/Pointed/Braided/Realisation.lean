/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.GroupTheory.AbelianThreeCocycle.Trivial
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

namespace groupCohomology

/-- Two abelian 3-cocycles with the same diagonal differ by the coboundary of a 2-cochain `ψ`,
in the form used to compare the categories of graded vector spaces. -/
theorem mulAbelianCocycles₃.exists_cochain_of_diag_eq {G A : Type*} [CommGroup G] [CommGroup A]
    {ζ ζ' : mulAbelianCocycles₃ G A} (hq : ∀ a, ζ.1.2 a a = ζ'.1.2 a a) :
    ∃ ψ : G → G → A,
      (∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c) ∧
      ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a := by
  obtain ⟨ψ, hω, hc⟩ := IsAbelianMulCocycle₃.exists_coboundary_of_diag_eq_one
    ((ζ / ζ' : mulAbelianCocycles₃ G A).2) fun a => div_eq_one.2 (hq a)
  refine ⟨ψ, fun a b c => ?_, fun a b => ?_⟩
  · have h := hω a b c
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h
    change ζ.1.1 a b c / ζ'.1.1 a b c = _ at h
    apply Additive.ofMul.injective
    have h := congrArg Additive.ofMul h
    simp only [ofMul_mul, ofMul_div] at h ⊢
    linear_combination (norm := abel) -h
  · have h := congrArg Additive.ofMul (hc a b)
    change Additive.ofMul (ζ.1.2 a b / ζ'.1.2 a b) = _ at h
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv] at h ⊢
    linear_combination (norm := abel) h

end groupCohomology

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

/-- If an isomorphism `e` of groups carries the diagonal `g ↦ c g g` of one abelian 3-cocycle to
that of another, their categories of graded vector spaces are braided equivalent. -/
theorem isBraidedEquivalent_of_diag_eq {k : Type u} [Field k] {G : Type w} [CommGroup G]
    {H : Type v} [CommGroup H] (e : G ≃* H) {ζ : mulAbelianCocycles₃ G kˣ}
    {ζ' : mulAbelianCocycles₃ H kˣ} (hq : ∀ g, ζ'.1.2 (e g) (e g) = ζ.1.2 g g) :
    IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      (VecG k (mulAbelianCocycles₃.toCocycle ζ')) := by
  obtain ⟨ψ, hω, hc⟩ := mulAbelianCocycles₃.exists_cochain_of_diag_eq (ζ := ζ)
    (ζ' := mulAbelianCocycles₃.comap e.toMonoidHom ζ') fun g => (hq g).symm
  obtain ⟨F, hB, hF, -⟩ := exists_isBraidedEquivalence_comap e ζ'
  exact (isBraidedEquivalent_of_cohomologous ψ hω hc).trans ⟨F, hB, hF⟩

end VecG

end CatLib.TensorCategory
