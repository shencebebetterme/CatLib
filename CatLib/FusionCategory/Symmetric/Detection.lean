module

public import CatLib.CategoryTheory.Monoidal.OperatorCharacter
public import CatLib.CategoryTheory.Monoidal.OperatorRadical
public import CatLib.CategoryTheory.Monoidal.OperatorRealization
public import CatLib.CategoryTheory.Monoidal.TruncatedSymmetric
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
  have stage (n : ℕ) := exists_commuting_operators (lower k X n) (raise k X n)
    (lower_comm k X n) ((operatorsCommute_self_iff _).mp (raise_comm k X n))
  choose W a b ι l r c inj zero val using stage
  let a' : OperatorFamily W X := a
  let b' : OperatorFamily W (Xᘁ : C) := b
  let t := scalar k W ((a'.product b').pre (η_ X (Xᘁ)))
  refine ⟨W, a', b', ⟨l,r,c⟩, ?_⟩
  rintro ⟨n,hn⟩
  have calc_step (i : ℕ) : ι n ((step k X n)^[i] (𝟙 _)) =
      ι n (𝟙 _) ≫ (t n ^ i).asHom := by
    induction i with
    | zero => exact (Category.comp_id _).symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', step, val, ih, pow_succ']
      exact Category.assoc _ _ _
  have e : t n ^ n = 0 := by
    simpa only [Pi.pow_apply, Pi.zero_apply] using congrFun hn n
  apply iterate_ne_zero k X n (hs n)
  apply inj n
  rw [calc_step, e, zero]
  exact Limits.comp_zero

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
