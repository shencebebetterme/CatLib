/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Semisimple.TensorClass.
-/
module
public import CatLib.CategoryTheory.Semisimple.Fusion.Properties
public import CatLib.CategoryTheory.Semisimple.TensorClass

@[expose] public section
/-! # Multiplicity functions of tensor products -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Biproduct

variable {ι : Type w} [Fintype ι] (S : ι → C) [HasBiproduct S]

/-- The dimension of the space of morphisms out of a finite biproduct is the sum of the
dimensions of the spaces of morphisms out of the summands. -/
theorem finrank_biproduct_hom_eq_sum (W : C) [∀ i, Module.Finite k (S i ⟶ W)] :
    finrank k (⨁ S ⟶ W) = ∑ i, finrank k (S i ⟶ W) := by
  let e : (⨁ S ⟶ W) ≃ₗ[k] (∀ i, S i ⟶ W) :=
    { toFun := fun f i => biproduct.ι S i ≫ f
      invFun := fun g => biproduct.desc g
      map_add' := fun f g => by ext i; simp
      map_smul' := fun r f => by ext i; simp
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext i; simp }
  rw [e.finrank_eq, finrank_pi_fintype]

end Biproduct

section MorphismFormula

variable {I : Type*} [Fintype I] (V : I → C)

omit [Fintype I] in
/-- The multiplicity function of an object isomorphic to a member `V i₀` of a family with
`finrank k (V i ⟶ V j) = if i = j then 1 else 0` is the indicator function of `i₀`. -/
theorem finrank_hom_of_iso_self [DecidableEq I]
    (hV : ∀ i j, finrank k (V i ⟶ V j) = if i = j then 1 else 0) {X : C} {i₀ : I}
    (e : X ≅ V i₀) (j : I) :
    finrank k (V j ⟶ X) = (Pi.single i₀ 1 : I → ℕ) j := by
  rw [(Linear.homCongr k (Iso.refl (V j)) e).finrank_eq, hV, Pi.single_apply]

end MorphismFormula

end CategoryTheory.Semisimple
