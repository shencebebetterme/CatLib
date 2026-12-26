/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Semisimple.Split

@[expose] public section
/-! # Dimensions of morphism spaces of finite direct sums of split simple objects -/

namespace CategoryTheory.Semisimple

open Module

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- Morphisms out of a decomposed object are the families of morphisms out of its summands,
as a linear equivalence. -/
def homEquiv (D : Decomposition X Z) (B : C) : (Z ⟶ B) ≃ₗ[k] (∀ j, X (D.idx j) ⟶ B) where
  toFun f j := D.ι j ≫ f
  map_add' f g := by
    funext j
    exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' r f := by
    funext j
    exact Linear.comp_smul _ _ _ _ _ _
  invFun g := ∑ j, D.π j ≫ g j
  left_inv f := D.total_comp f
  right_inv g := by
    funext j
    change D.ι j ≫ ∑ j', D.π j' ≫ g j' = g j
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← Category.assoc, D.ι_π, Category.id_comp]
    · intro j' _ hj'
      rw [← Category.assoc, D.ι_π_ne j j' (Ne.symm hj'), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The dimension of the space of morphisms out of a decomposed object is the sum of the
dimensions of the spaces of morphisms out of its summands. -/
theorem finrank_hom_eq_sum (D : Decomposition X Z) (B : C) [∀ i, Module.Finite k (X i ⟶ B)] :
    finrank k (Z ⟶ B) = ∑ j, finrank k (X (D.idx j) ⟶ B) := by
  rw [(D.homEquiv (k := k) B).finrank_eq, finrank_pi_fintype]

/-- The dimension of `Z ⟶ X i` is the number of summands of type `i` in a decomposition
of `Z`. -/
theorem finrank_hom_to [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    finrank k (Z ⟶ X i) = Fintype.card {j : Fin D.n // D.idx j = i} := by
  have hfin : ∀ i' : I, Module.Finite k (X i' ⟶ X i) := fun i' => by
    by_cases h : i' = i
    · subst h
      refine Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ (𝟙 (X i'))) fun f => ?_
      obtain ⟨c, rfl⟩ := hs i' f
      exact ⟨c, rfl⟩
    · have := o h
      infer_instance
  rw [D.finrank_hom_eq_sum, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => finrank_hom_family o hs h0 (D.idx j) i

/-- A member of the family occurs in a decomposed object with the same multiplicity whether
counted by morphisms to it or from it. -/
theorem finrank_hom_comm (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    finrank k (Z ⟶ X i) = finrank k (X i ⟶ Z) := by
  classical
  rw [D.finrank_hom_to o hs h0 i, D.finrank_hom o hs h0 i]

end Decomposition

end CategoryTheory.Semisimple
