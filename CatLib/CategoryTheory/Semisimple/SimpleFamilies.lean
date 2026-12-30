/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Linear.Biproduct
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
/-! # Multiplicities in semisimple objects -/

open CategoryTheory CategoryTheory.Limits Module

universe v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Biproduct

variable {ι : Type*} [Fintype ι] (S : ι → C) [HasBiproduct S]

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

open scoped Classical in
/-- Over an algebraically closed field, the dimension of the space of morphisms from a simple
object `W` to a finite biproduct of simple objects is the number of summands isomorphic
to `W`. -/
theorem finrank_hom_biproduct (W : C) [Simple W] [∀ i, Simple (S i)] :
    finrank k (W ⟶ ⨁ S) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(CatLib.homBiproductLinearEquiv k W S).finrank_eq, finrank_pi_fintype, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => finrank_hom_simple_simple k W (S i)

open scoped Classical in
/-- Over an algebraically closed field, the dimension of the space of morphisms from a finite
biproduct of simple objects to a simple object `W` is the number of summands isomorphic
to `W`. -/
theorem finrank_biproduct_hom (W : C) [Simple W] [∀ i, Simple (S i)] :
    finrank k (⨁ S ⟶ W) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(CatLib.biproductHomLinearEquiv k S W).finrank_eq, finrank_pi_fintype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_hom_simple_simple k (S i) W]
  exact if_congr ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩ rfl rfl

end Biproduct

section Decomposition

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)] {A : C}

open scoped Classical in
/-- The multiplicity of a simple object `W` in an object `A` isomorphic to a finite biproduct of
simple objects, counted with morphisms into `A`. -/
theorem finrank_hom_of_iso_biproduct (e : A ≅ ⨁ S) (W : C) [Simple W] :
    finrank k (W ⟶ A) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(Linear.homCongr k (Iso.refl W) e).finrank_eq, finrank_hom_biproduct]

open scoped Classical in
/-- The multiplicity of a simple object `W` in an object `A` isomorphic to a finite biproduct of
simple objects, counted with morphisms out of `A`. -/
theorem finrank_hom_of_iso_biproduct' (e : A ≅ ⨁ S) (W : C) [Simple W] :
    finrank k (A ⟶ W) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(Linear.homCongr k e (Iso.refl W)).finrank_eq, finrank_biproduct_hom]

/-- For an object `A` isomorphic to a finite biproduct of simple objects and a simple object
`W`, the spaces of morphisms `W ⟶ A` and `A ⟶ W` have the same dimension. -/
theorem finrank_hom_comm_of_iso_biproduct (e : A ≅ ⨁ S) (W : C) [Simple W] :
    finrank k (W ⟶ A) = finrank k (A ⟶ W) := by
  classical
  rw [finrank_hom_of_iso_biproduct e, finrank_hom_of_iso_biproduct' e]

/-- An object isomorphic to a finite biproduct of simple objects whose endomorphism space is
one-dimensional is simple. -/
theorem simple_of_finrank_end_eq_one (e : A ≅ ⨁ S) (h : finrank k (A ⟶ A) = 1) : Simple A := by
  classical
  have h₁ : finrank k (⨁ S ⟶ ⨁ S) = 1 := by
    rw [← h]; exact (Linear.homCongr k e e).finrank_eq.symm
  have h₂ : finrank k (⨁ S ⟶ ⨁ S) = ∑ i, finrank k (⨁ S ⟶ S i) := by
    rw [(CatLib.homBiproductLinearEquiv k (⨁ S) S).finrank_eq, finrank_pi_fintype]
  have h₃ : ∀ i, 1 ≤ finrank k (⨁ S ⟶ S i) := by
    intro i
    rw [← finrank_hom_comm_of_iso_biproduct (Iso.refl _) (S i),
      finrank_hom_of_iso_biproduct (Iso.refl _) (S i)]
    exact Finset.card_pos.mpr ⟨i, by simpa using ⟨Iso.refl (S i)⟩⟩
  have h₄ : Fintype.card ι ≤ 1 := by
    calc Fintype.card ι = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i, finrank k (⨁ S ⟶ S i) := Finset.sum_le_sum fun i _ => h₃ i
      _ = 1 := by rw [← h₂, h₁]
  have h₅ : Fintype.card ι ≠ 0 := by
    intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    rw [h₂, Finset.univ_eq_empty, Finset.sum_empty] at h₁
    exact zero_ne_one h₁
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by omega : Fintype.card ι = 1)
  exact Simple.of_iso (e ≪≫ biproductUniqueIso S)

end Decomposition

end CategoryTheory.Semisimple
