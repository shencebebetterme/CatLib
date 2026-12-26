/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Morphisms from a decomposed object to a member of a split family; finiteness of split families.
-/
public import CatLib.CategoryTheory.Semisimple.MorphismFormula
public import CatLib.CategoryTheory.Semisimple.SplitDimension

@[expose] public section
/-! # Morphisms into a member of a split family -/

namespace CategoryTheory.Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- A cyclic additive function on endomorphisms takes the identity of a decomposed object to
the sum over the family of the multiplicity `dim (X i ⟶ Z)` times its value on the identity
of `X i`. -/
theorem cyclic_id_eq_sum_finrank_smul [Fintype I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M) (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) :
    τ Z (𝟙 Z) = ∑ i, Module.finrank k (X i ⟶ Z) • τ (X i) (𝟙 (X i)) := by
  rw [D.cyclic_eq_sum τ hzero hadd hcyc, ← D.sum_idx o hs h0 fun i => τ (X i) (𝟙 (X i))]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.id_comp, D.ι_π]

/-- A cyclic additive function on endomorphisms takes the identity of a decomposed object to
the sum over the family of the multiplicity `dim (Z ⟶ X i)` times its value on the identity
of `X i`. -/
theorem cyclic_id_eq_sum_finrank_to_smul [Fintype I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) :
    τ Z (𝟙 Z) = ∑ i, Module.finrank k (Z ⟶ X i) • τ (X i) (𝟙 (X i)) := by
  rw [D.cyclic_id_eq_sum_finrank_smul o hs h0 τ hzero hadd hcyc]
  exact Finset.sum_congr rfl fun i _ => by rw [D.finrank_hom_comm o hs h0 i]

end Decomposition

section SchurFinite

open CategoryTheory.Limits

variable {k : Type*} [Semiring k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]

end SchurFinite

end CategoryTheory.Semisimple
