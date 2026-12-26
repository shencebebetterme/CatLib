/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Squares between the forgetful 1-morphisms of split monads.
-/
public import CatLib.TwoCategory.Reduction.PointwiseSplit.Equivalence

@[expose] public section
/-! # Squares between forgetful 1-morphisms -/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' : B}

end CategoryTheory.Bicategory

namespace CatLib.TwoCategory.Reduction.Codescent

variable {D : Type u} [Bicategory.{w, v} D] {a c a' c' : D} {p : a ⟶ a} {μ : p ≫ p ⟶ p}
  {η : 𝟙 a ⟶ p} {l : a ⟶ c} (S : Codescent μ η l)

/-- The identification with the monad is equivariant. -/
theorem act_ψ : S.act ▷ S.r ≫ S.ψ.hom = (α_ p l S.r).hom ≫ p ◁ S.ψ.hom ≫ μ := by
  rw [← cancel_epi (S.ψ.hom ▷ l ▷ S.r), ← comp_whiskerRight_assoc, S.ψ_act]
  calc _ = (α_ (l ≫ S.r) l S.r).hom ≫ ((α_ l S.r (l ≫ S.r)).hom ≫ l ◁ (α_ S.r l S.r).inv ≫
        l ◁ S.ε ▷ S.r ≫ l ◁ (λ_ S.r).hom ≫ S.ψ.hom) := by bicategory
    _ = _ := by rw [S.mul_ψ]; simp

variable {p' : a' ⟶ a'} {μ' : p' ≫ p' ⟶ p'} {η' : 𝟙 a' ⟶ p'} {l' : a' ⟶ c'}
  (S' : Codescent μ' η' l') {u : a ⟶ a'} {v : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'}
  {σ : l ≫ v ≅ u ≫ l'}

end CatLib.TwoCategory.Reduction.Codescent
