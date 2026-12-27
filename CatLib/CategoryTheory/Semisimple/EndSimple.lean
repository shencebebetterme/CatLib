/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Endomorphisms of a simple object over an algebraically closed field.
-/
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # Endomorphisms of a simple object over an algebraically closed field -/

universe w w' v u

/-- Over an algebraically closed field `k`, every element of a nontrivial finite-dimensional
`k`-algebra without zero divisors is a scalar: the map from `k` is bijective. -/
theorem Algebra.bijective_algebraMap_of_noZeroDivisors (k : Type w) [Field k] [IsAlgClosed k]
    (A : Type v) [Ring A] [Algebra k A] [Nontrivial A] [NoZeroDivisors A] [Module.Finite k A] :
    Function.Bijective (algebraMap k A) :=
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  IsAlgClosed.algebraMap_bijective_of_isIntegral

namespace CategoryTheory

open Limits

/-- In a category whose objects are finite direct sums of simple objects and in which nonzero
morphisms between simple objects compose to nonzero morphisms, the endomorphism ring of a simple
object has no zero divisors. -/
theorem noZeroDivisors_end_of_simple {C : Type u} [Category.{v} C] [Preadditive C]
    [CatLib.HasSchurDecomposition C] (X : C) [Simple X] : NoZeroDivisors (End X) :=
  ⟨fun {f g} h => by
    by_contra hc
    push Not at hc
    exact CatLib.HasSchurDecomposition.comp_ne_zero (f := g.asHom) (g := f.asHom)
      (fun he => hc.2 (End.ext he)) (fun he => hc.1 (End.ext he)) (congrArg End.asHom h)⟩

/-- The endomorphism ring of a simple object is nontrivial. -/
theorem nontrivial_end_of_simple {C : Type u} [Category.{v} C] [Preadditive C] (X : C)
    [Simple X] : Nontrivial (End X) :=
  ⟨⟨1, 0, fun h => id_nonzero X (congrArg End.asHom h)⟩⟩

/-- Schur's lemma over an algebraically closed field `k`: in a `k`-linear category whose objects
are finite direct sums of simple objects and in which nonzero morphisms between simple objects
compose to nonzero morphisms, every endomorphism of a simple object with a finite-dimensional
space of endomorphisms is a scalar multiple of the identity, for a unique scalar. -/
theorem bijective_algebraMap_end_of_simple (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [CatLib.HasSchurDecomposition C] (X : C) [Simple X]
    [Module.Finite k (End X)] : Function.Bijective (algebraMap k (End X)) :=
  have := noZeroDivisors_end_of_simple X
  have := nontrivial_end_of_simple X
  Algebra.bijective_algebraMap_of_noZeroDivisors k (End X)

/-- Schur's lemma as a scalar formula in a finite semisimple category. -/
theorem Linear.IsFiniteSemisimple.end_eq_smul_id {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] (h : IsFiniteSemisimple k C)
    {X : C} [Simple X] (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  have := h.finiteDimensional_hom X X
  have : Module.Finite k (End X) := Module.Finite.equiv (End.linearEquiv (R := k)).symm
  obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k X).surjective (End.of f)
  exact ⟨c, congrArg End.asHom <| hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

end CategoryTheory
