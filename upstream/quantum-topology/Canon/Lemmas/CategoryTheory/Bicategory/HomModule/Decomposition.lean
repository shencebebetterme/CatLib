/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Objects of a finite semisimple 2-category are direct sums of simple ones.
-/
public import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed

@[expose] public section
/-! # Decomposition of objects into simple objects -/

universe w w' v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w', v} B]

/-- Two 2-morphisms into a retract agree when they agree after composing with the 1-morphism that
embeds it. -/
theorem eq_of_whiskerRight_eq_of_section {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 b ⟶ r ≫ l)
    (ε : r ≫ l ⟶ 𝟙 b) (hηε : η ≫ ε = 𝟙 (𝟙 b)) {f f' : c ⟶ b} {θ θ' : f ⟶ f'}
    (h : θ ▷ r = θ' ▷ r) : θ = θ' := by
  have key (t : f ⟶ f') : t = (ρ_ f).inv ≫ f ◁ η ≫ (α_ f r l).inv ≫ (t ▷ r) ▷ l ≫
      (α_ f' r l).hom ≫ f' ◁ ε ≫ (ρ_ f').hom := by
    calc t = (ρ_ f).inv ≫ f ◁ (η ≫ ε) ≫ t ▷ 𝟙 b ≫ (ρ_ f').hom := by simp [hηε]
      _ = (ρ_ f).inv ≫ f ◁ η ≫ t ▷ (r ≫ l) ≫ f' ◁ ε ≫ (ρ_ f').hom := by
        rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = _ := by simp only [whiskerRight_comp, Category.assoc]
  rw [key θ, key θ', h]

/-- The counit of a splitting with a section of an idempotent monad is invertible. -/
theorem isIso_counit_of_mono_mul {b c : B} {p : b ⟶ b} [MonObj p] [Mono (monadMul p)] {l : b ⟶ c}
    {r : c ⟶ b} (S : MonadSplitting p l r) [IsSplitEpi S.adj.counit] : IsIso S.adj.counit := by
  have hs : section_ S.adj.counit ≫ S.adj.counit = 𝟙 _ := IsSplitEpi.id _
  have hmono : Mono (l ◁ (S.adj.counit ▷ r)) := by
    rw [show l ◁ (S.adj.counit ▷ r) = l ◁ (α_ r l r).hom ≫ (α_ l r (l ≫ r)).inv ≫
      (S.ψ.hom ▷ (l ≫ r) ≫ p ◁ S.ψ.hom ≫ monadMul p) ≫ S.ψ.inv ≫ l ◁ (λ_ r).inv by
        rw [← S.mul_ψ]; simp]
    infer_instance
  refine ⟨section_ S.adj.counit, ?_, hs⟩
  apply eq_of_whiskerRight_eq_of_section _ _ hs
  apply eq_of_whiskerLeft_eq_of_section _ _ hs
  rw [← cancel_mono (l ◁ (S.adj.counit ▷ r))]
  simp [← whiskerLeft_comp, ← comp_whiskerRight, hs]

variable [∀ a b : B, Preadditive (a ⟶ b)]

variable {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

end CategoryTheory.Bicategory
