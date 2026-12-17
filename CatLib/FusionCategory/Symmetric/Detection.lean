/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:14:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorDetection
public import CatLib.CategoryTheory.Monoidal.OperatorRadical
public import CatLib.FusionCategory.Symmetric.PositiveOver
public import CatLib.FusionCategory.Symmetric.OperatorFiniteValues

/-!
# Detecting an object by a multiplicative scalar evaluation

At stage `n` use operators on the internal endomorphisms of the truncated
tensor space. The pairing of the two generating families detects `Symⁿ X`.
All these summands survive for positive symmetry, so the pairing is not
nilpotent in the product of the stage algebras. A character away from it
leaves a nonzero class with parameter `X`.

This is the finite-stage analogue of adjoining a vector and covector with
nonzero contraction in Deligne's construction of a fiber functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory OperatorFamily TruncatedSymmetric
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

/-- A commuting pair whose contraction is not nilpotent, simultaneously
detecting all degrees via a countable family of finite objects. -/
theorem exists_nonnilpotent_pair_over (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    (X : C) (hs : ∀ n, symmetrizer k X n ≠ 0) :
    ∃ (W : ℕ → C) (a : OperatorFamily W X) (b : OperatorFamily W (Xᘁ : C)),
      CommutingPair a b ∧ ¬ IsNilpotent (scalar k W ((a.product b).pre (η_ X (Xᘁ)))) := by
  exact exists_nonnilpotent_pair_of_dual k X hs

/-- Every nonzero object has a family surviving the radical of some
character. All stages of the construction are objects of `C`. -/
theorem IsPositiveSymmetricOver.exists_detecting_character (h : IsPositiveSymmetricOver k C)
    (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ (W : ℕ → C) (S : OperatorSystem k W) (χ : S.Character) (a : OperatorFamily W X),
      a ∈ S.space X ∧ ¬ χ.Equivalent a 0 := by
  obtain ⟨W,a,b,p,hn⟩ := exists_nonnilpotent_pair_over k X (h.symmetrizer_ne_zero X hx)
  let S := p.system k
  have ha : a ∈ S.space X := word_mem_self a b k .left
  have hb : b ∈ S.space (Xᘁ : C) := word_mem_self a b k .right
  obtain ⟨χ, ne⟩ := S.exists_character_of_finite_values
    (fun χ => OperatorSystem.CharacterOver.finite_values h p χ)
    (S.pre (S.product ha hb) (η_ X (Xᘁ))) hn
  refine ⟨W,S,χ,a,ha,fun e => ne ?_⟩
  rw [e b hb _, zero_product, zero_pre, map_zero]

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

theorem exists_nonnilpotent_pair (X : C) (hs : ∀ n, symmetrizer ℂ X n ≠ 0) :
    ∃ (W : ℕ → C) (a : OperatorFamily W X) (b : OperatorFamily W (Xᘁ : C)),
      CommutingPair a b ∧ ¬ IsNilpotent (scalar ℂ W ((a.product b).pre (η_ X (Xᘁ)))) :=
  exists_nonnilpotent_pair_over ℂ X hs

theorem IsPositiveSymmetric.exists_detecting_character (h : IsPositiveSymmetric C)
    (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ (W : ℕ → C) (S : OperatorSystem ℂ W) (χ : S.Character) (a : OperatorFamily W X),
      a ∈ S.space X ∧ ¬ χ.Equivalent a 0 :=
  h.toOver.exists_detecting_character X hx

end CatLib
