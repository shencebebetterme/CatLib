/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:21:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorPermutationPair
public import CatLib.CategoryTheory.Monoidal.SymmetricDichotomy

/-! # Odd lines exchange symmetric and exterior powers

A self-inverse object whose self-braiding is minus the identity is
the odd line used in Deligne's super splitting procedure. The diagonal
permutation action identifies the alternating projector on X with
the symmetric projector on L ⊗ X, up to tensoring by a power of L.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits AlternatingPower TensorPermutation
open InvolutiveCrossing Preadditive
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- The data of a self-inverse odd line. -/
structure OddLine (L : C) where
  square : L ⊗ L ≅ 𝟙_ C
  sign : (β_ L L).hom = -𝟙 _

namespace OddLine
variable {L : C} (u : OddLine L)
include u

/-- Tensoring with a power of an odd line reflects zero morphisms. -/
theorem reflect_zero {X Y : C} (f : X ⟶ Y) (n : ℕ) (h : obj L n ◁ f = 0) : f = 0 := by
  have unit {X Y : C} (f : X ⟶ Y) (e : (𝟙_ C) ◁ f = 0) : f = 0 := by
    apply (cancel_epi (λ_ X).hom).mp
    rw [← leftUnitor_naturality, e, zero_comp, comp_zero]
  induction n generalizing X Y with
  | zero => exact unit f h
  | succ n ih =>
    change (obj L n ⊗ L) ◁ f = 0 at h
    have z : obj L n ◁ L ◁ f = 0 := by
      rw [tensor_whiskerLeft_symm, h, zero_comp, comp_zero]
    have q := ih (L ◁ f) z
    have p : (L ⊗ L) ◁ f = 0 := by
      rw [tensor_whiskerLeft, q]
      simp
    apply unit f
    apply (cancel_epi (u.square.hom ▷ X)).mp
    rw [← whisker_exchange, p, zero_comp, comp_zero]

/-- Adjacent permutations of odd factors act by minus the identity. -/
theorem adjacent_sign (n i : ℕ) (hi : i+1 < n) :
    (tensorCrossing L).adjacent (𝟙_ C) n i = -𝟙 _ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        change rightSwap L _ = _
        have e : obj L n ◁ (-𝟙 (L ⊗ L)) = -(obj L n ◁ 𝟙 _) :=
          (tensorLeft (obj L n)).map_neg
        rw [rightSwap, u.sign, e, whiskerLeft_id, neg_comp, Category.id_comp, comp_neg,
          Iso.hom_inv_id]
        rfl
    | succ i =>
      rw [adjacent, ih i (by omega), Functor.map_neg, CategoryTheory.Functor.map_id]

variable (k : Type*) [Field k] [Linear k C]

theorem alternating_invariant (X : C) (n i : ℕ) (hi : i+1 < n) :
    (obj L n ◁ antisymmetrizer k X n) ≫ (separate L X n).inv ≫
        (tensorCrossing (L ⊗ X)).adjacent (𝟙_ C) n i =
      (obj L n ◁ antisymmetrizer k X n) ≫ (separate L X n).inv := by
  let g := (tensorCrossing X).adjacent (𝟙_ C) n i
  have e : ((-𝟙 (obj L n)) ⊗ₘ g) = obj L n ◁ (-g) := by
    rw [tensorHom_def]
    change (tensorRight _).map (-𝟙 _) ≫ _ = (tensorLeft _).map (-g)
    rw [Functor.map_neg,CategoryTheory.Functor.map_id,neg_comp,Category.id_comp,Functor.map_neg]
    rfl
  have a : antisymmetrizer k X n ≫ (-g) = antisymmetrizer k X n := by
    rw [show -g = (tensorCrossing X).neg.adjacent (𝟙_ C) n i from
      ((tensorCrossing X).neg_adjacent _ n i hi).symm]
    exact (tensorCrossing X).neg.projector_fixed _ _ _ _
      ((tensorCrossing X).neg.adjacent_mem _ _ _ hi)
  apply (cancel_mono (separate L X n).hom).mp
  rw [Category.assoc, Category.assoc, separate_adjacent L X n i hi, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, u.adjacent_sign n i hi, e,
    ← whiskerLeft_comp, a]

variable [CharZero k]

/-- Nonzero exterior powers give nonzero symmetric powers after a parity shift. -/
theorem symmetrizer_ne_zero (X : C) (n : ℕ) (h : antisymmetrizer k X n ≠ 0) :
    symmetrizer k (L ⊗ X) n ≠ 0 := by
  intro z
  have e := (tensorCrossing (L ⊗ X)).comp_projector (𝟙_ C) k n
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    ((obj L n ◁ antisymmetrizer k X n) ≫ (separate L X n).inv) (by
      intro g hg
      obtain ⟨i,hi,rfl⟩ := (tensorCrossing _).adjacent_index _ hg
      rw [Category.assoc,u.alternating_invariant k X n i hi])
  unfold symmetrizer at z
  rw [z,comp_zero] at e
  apply h
  apply u.reflect_zero _ n
  apply (cancel_mono (separate L X n).inv).mp
  rw [zero_comp,← e]

/-- Every nonzero dualizable remainder admits either an even or odd
symmetric splitting step. -/
theorem split_alternative (X : C) [HasRightDual X] (h : ¬ IsZero X) :
    (∀ n, symmetrizer k X n ≠ 0) ∨ (∀ n, symmetrizer k (L ⊗ X) n ≠ 0) :=
  (symmetrizer_or_antisymmetrizer k h).imp_right fun q n => u.symmetrizer_ne_zero k X n (q n)

end OddLine
end CatLib
