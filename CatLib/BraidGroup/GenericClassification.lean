/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/AlgebraicSet/ProperZeroLocus, TemperleyLieb/GenericClassification/Proofs, BMW/GenericSimples/Proofs.
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import CatLib.BraidGroup.BMW.GenericSemisimple
public import CatLib.BraidGroup.Hecke.SkeinClassification
public import CatLib.TemperleyLieb.GenericClassification
public import CatLib.CategoryTheory.Semisimple.SimpleClassModule

@[expose] public section

/-!
# Zeros of a nonzero polynomial as a proper algebraic subset

Over an infinite field, the zeros of a nonzero polynomial form a proper algebraic subset of the
affine space: they are the zero locus of the ideal that the polynomial spans, and that zero locus
is not the whole space.
-/

open Polynomial in
/-- The zeros of a nonzero polynomial in several variables over an infinite field form a proper
algebraic subset: there is an ideal whose zero locus is not the whole space and outside of which
the polynomial does not vanish. -/
theorem MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero {σ K : Type*} [Field K]
    [Infinite K] {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ I : Ideal (MvPolynomial σ K), MvPolynomial.zeroLocus K I ≠ Set.univ ∧
      ∀ x : σ → K, x ∉ MvPolynomial.zeroLocus K I → MvPolynomial.eval x f ≠ 0 := by
  refine ⟨Ideal.span {f}, fun h => hf ?_, fun x hx h0 => hx ?_⟩
  · refine MvPolynomial.funext fun x => ?_
    have hx : x ∈ MvPolynomial.zeroLocus K (Ideal.span {f}) := h ▸ Set.mem_univ x
    rw [map_zero]
    exact (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval x) _).symm.trans (hx f (Ideal.subset_span rfl))
  · rw [MvPolynomial.zeroLocus_span]
    rintro p rfl
    exact (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval x) _).trans h0

open Polynomial in
/-- The roots of a nonzero polynomial in one variable over an infinite field form a proper
algebraic subset of the line: there is an ideal of polynomials in one variable whose zero locus
is not the whole line and outside of which the polynomial does not vanish. -/
theorem Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero {K : Type*} [Field K]
    [Infinite K] {f : K[X]} (hf : f ≠ 0) :
    ∃ I : Ideal (MvPolynomial (Fin 1) K), MvPolynomial.zeroLocus K I ≠ Set.univ ∧
      ∀ τ : K, ![τ] ∉ MvPolynomial.zeroLocus K I → f.eval τ ≠ 0 := by
  have key : ∀ x : Fin 1 → K,
      MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f) = f.eval (x 0) := by
    intro x
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X]
    have : (MvPolynomial.eval x).comp (algebraMap K (MvPolynomial (Fin 1) K)) = RingHom.id K := by
      ext r
      simp
    rw [this, Polynomial.eval₂_id]
  have hg : Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f ≠ (0 : MvPolynomial (Fin 1) K) := by
    intro h0
    refine hf (Polynomial.funext fun τ => ?_)
    have := key ![τ]
    rw [h0, map_zero] at this
    rw [Polynomial.eval_zero]
    exact this.symm
  obtain ⟨I, hI, h⟩ := MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hg
  refine ⟨I, hI, fun τ hτ => ?_⟩
  have := h ![τ] hτ
  rwa [key] at this

/-!
# Generic semisimplicity of the Birman–Murakami–Wenzl, Hecke and Temperley–Lieb algebras: proof
-/

/-- The BMW classification holds outside a closed set missing at least one pair
of units. The short presentation has the same universal property by
`CatLib.BMWAlgebra.existsUnique_algHom_of_crossings` and `CatLib.BMWAlgebra.e_g_inv_e`. -/
theorem CatLib.BMWAlgebra.generic_finite_semisimple_simpleClass.{v} (n : ℕ) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
      (∃ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ MvPolynomial.zeroLocus ℂ I) ∧
      ∀ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ MvPolynomial.zeroLocus ℂ I →
        Module.Finite ℂ (CatLib.BMWAlgebra ℂ l m n) ∧
        IsSemisimpleRing (CatLib.BMWAlgebra ℂ l m n) ∧
        Nonempty ((Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) ≃
          CatLib.SimpleClass (ModuleCat.{v} (CatLib.BMWAlgebra ℂ l m n))) := by
  obtain ⟨f, hf, h⟩ := CatLib.BMWAlgebra.generic_semisimple_classification.{v} n

  have hne : f * MvPolynomial.X 0 * MvPolynomial.X 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf (MvPolynomial.X_ne_zero 0)) (MvPolynomial.X_ne_zero 1)
  obtain ⟨I, hI, hgood⟩ := MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hne
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hgood
  obtain ⟨x, hx⟩ : ∃ x, x ∉ MvPolynomial.zeroLocus ℂ I := by
    by_contra! hall
    exact hI (Set.eq_univ_of_forall hall)
  have hxx : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  refine ⟨I, ⟨Units.mk0 _ (hgood x hx).1.2, Units.mk0 _ (hgood x hx).2, ?_⟩, fun l m hlm => ?_⟩
  · simpa only [Units.val_mk0, hxx] using hx
  obtain ⟨hss, V, a, b, c⟩ := h l m (hgood _ hlm).1.1
  exact ⟨CatLib.BMWAlgebra.finite l m n, hss, CatLib.nonempty_equiv_simpleClass_moduleCat.{v} V a b c⟩

/-- The Birman–Murakami–Wenzl, Hecke and Temperley–Lieb algebras are semisimple for generic
parameters, and their simple modules are labelled by partitions.

Route: the source (Ohtsuki's problem list, §6.3) states the result without proof and refers to
Murakami and to Birman and Wenzl for an analysis of the Birman–Murakami–Wenzl algebra; no lemma is
cited there, so each of the three conjuncts has a lemma of this library, all three by one principle.
Deformation (`CatLib.RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center`): in a family of
algebras with a basis over a ring of parameters, if one fibre is semisimple then all fibres outside
the zeros of one function are semisimple and their centres have the same dimension; over `ℂ` the
dimension of the centre counts the simple modules (`CatLib.SimpleCount.exists_simple_family`).
Temperley–Lieb algebra: `CatLib.TemperleyLieb.exists_polynomial_classification`, the family over `ℂ[X]` on
the basis of diagrams, with the fibre at loop value `2 + 1 / 2` semisimple by the Jones–Wenzl
idempotents (`CatLib.TemperleyLieb.isSemisimpleRing_and_standardModule`). Hecke algebra:
`CatLib.Hecke.BraidQuotient.generic_semisimple_classification`, by the isomorphism of the quotient of the
algebra of braids at `A ≠ 0` with the Hecke algebra of parameter `q = A ^ 4`, a family over `ℂ[X]`
whose fibre at `q = 1` is the group algebra of the symmetric group (Maschke's theorem; the conjugacy
classes are the partitions of `n`). Birman–Murakami–Wenzl algebra:
`CatLib.BMWAlgebra.generic_semisimple_classification`. Its good fibres are the parameters
`(-i q ^ (2 m), i (q - q⁻¹))` of the tensor representations of the odd orthogonal braiding data, for
real `q > 1` and `n ≤ m` (`CatLib.BMW.isSemisimpleRing_and_finrank_center_of_real`): there Wenzl's
induction on the tower (`CatLib.BMWAlgebra.injective_of_tower`, with the lemma on the ideal of a basic
construction `CatLib.SandwichIdeal.eq_zero_of_mem_span_mul_mul_of_map_eq_zero`) shows that the tensor
representations are injective, their images are closed under adjoints for a positive definite form
(`CatLib.BMW.isSemisimpleRing_of_rep_injective`), and the centre of the algebra on `k + 2` strands is the
sum of the centres of its Hecke quotient and of the algebra on `k` strands
(`CatLib.BMWAlgebra.finrank_center_of_tower`, by `CatLib.CornerCenter.finrank_center_eq_add_of_corner`). These
points are dense for polynomials (`CatLib.BMW.exists_eval_ne_zero_of_infinite`), the algebra is generically
free over its ring of parameters, and the deformation principle gives the polynomial
(`CatLib.BMWAlgebra.generic_semisimple_classification_of_dense`).
Departures: Birman and Wenzl work over the field of fractions of the ring of parameters, with Jones'
basic construction, and Wenzl obtains semisimplicity from the nondegeneracy of the Markov trace,
computed from its weights, at all parameters that are not roots of unity; here the trace is positive
at the points of the tensor representations only, and the deformation principle carries
semisimplicity and the count of simple modules to the complement of the zeros of a polynomial, which
is not made explicit. The simple modules are counted, by the dimension of the centre, and are not
constructed from partitions. The three lemmas give a nonzero polynomial each; the proper algebraic
subset of the statement is the zero locus of the ideal that it spans
(`MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero`,
`Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero`). Each lemma gives a family of simple modules
indexed by the partitions, without repetition and containing a copy of every simple module;
`CatLib.nonempty_equiv_simpleClass_moduleCat` turns such a complete list into the bijection with
the isomorphism classes of simple modules. -/
theorem CatLib.generic_semisimple_classification_bmw_hecke_temperleyLieb.{v} (n : ℕ) :
    (∃ I : Ideal (MvPolynomial (Fin 2) ℂ), MvPolynomial.zeroLocus ℂ I ≠ Set.univ ∧
      ∀ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ MvPolynomial.zeroLocus ℂ I →
        IsSemisimpleRing (CatLib.BMWAlgebra ℂ l m n) ∧
        Nonempty ((Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) ≃
          CatLib.SimpleClass (ModuleCat.{v} (CatLib.BMWAlgebra ℂ l m n)))) ∧
    (∃ I : Ideal (MvPolynomial (Fin 1) ℂ), MvPolynomial.zeroLocus ℂ I ≠ Set.univ ∧
      ∀ A : ℂ, ![A] ∉ MvPolynomial.zeroLocus ℂ I →
        IsSemisimpleRing (CatLib.Hecke.BraidQuotient A n) ∧
        Nonempty (Nat.Partition n ≃
          CatLib.SimpleClass (ModuleCat.{v} (CatLib.Hecke.BraidQuotient A n)))) ∧
    (∃ I : Ideal (MvPolynomial (Fin 1) ℂ), MvPolynomial.zeroLocus ℂ I ≠ Set.univ ∧
      ∀ τ : ℂ, ![τ] ∉ MvPolynomial.zeroLocus ℂ I →
        IsSemisimpleRing (CatLib.TemperleyLieb.TL ℂ τ n) ∧
        Nonempty ({μ : Nat.Partition n // Multiset.card μ.parts ≤ 2} ≃
          CatLib.SimpleClass (ModuleCat.{v} (CatLib.TemperleyLieb.TL ℂ τ n)))) := by
  obtain ⟨I₁, ⟨l₀, m₀, h₀⟩, h₁⟩ := CatLib.BMWAlgebra.generic_finite_semisimple_simpleClass.{v} n
  obtain ⟨f₂, hf₂, h₂⟩ := CatLib.Hecke.BraidQuotient.generic_semisimple_classification n
  obtain ⟨f₃, hf₃, h₃⟩ := CatLib.TemperleyLieb.exists_polynomial_classification n
  obtain ⟨I₂, hI₂, g₂⟩ := Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hf₂
  obtain ⟨I₃, hI₃, g₃⟩ := Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hf₃
  refine ⟨⟨I₁, fun h => h₀ (h ▸ Set.mem_univ _), fun l m h => (h₁ l m h).2⟩,
    ⟨I₂, hI₂, fun A h => ?_⟩,
    ⟨I₃, hI₃, fun τ h => ?_⟩⟩
  · obtain ⟨hss, V, a, b, c⟩ := h₂ A (g₂ A h)
    exact ⟨hss, CatLib.nonempty_equiv_simpleClass_moduleCat.{v} V a b c⟩
  · obtain ⟨hss, V, a, b, c⟩ := h₃ τ (g₃ τ h)
    exact ⟨hss, CatLib.nonempty_equiv_simpleClass_moduleCat.{v} V a b c⟩
