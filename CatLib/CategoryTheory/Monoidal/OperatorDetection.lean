/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:48:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorCharacter
public import CatLib.CategoryTheory.Monoidal.OperatorRealization
public import CatLib.CategoryTheory.Monoidal.TruncatedSymmetric
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # Detecting the symmetric powers of a dualizable object

The finite stages of the creation and annihilation construction use only
finite biproducts and duals of tensor powers of the chosen object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits OperatorFamily TruncatedSymmetric InvolutiveCrossing
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (k : Type*) [Field k] [CharZero k] [Linear k C] [MonoidalLinear k C]
    (X : C) [HasRightDual X]

@[instance_reducible] def TruncatedSymmetric.leftDual (n : ℕ) : HasLeftDual (space X n) := by
  letI : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
  let aux (m : ℕ) : HasLeftDual (power (tensorRight X) (𝟙_ C) m) := by
    induction m with
    | zero => exact inferInstanceAs (HasLeftDual (𝟙_ C))
    | succ j h =>
      letI := h
      exact hasLeftDualTensor (X := power (tensorRight X) (𝟙_ C) j) (Y := X)
  letI (j : Fin (n+1)) : HasLeftDual (piece X n j) := aux j.val
  exact hasLeftDualOfBiproduct (piece X n) (Iso.refl _)

/-- The contraction of these two commuting families detects every symmetric
power on a corresponding finite stage. -/
theorem exists_nonnilpotent_pair_of_dual (hs : ∀ n, symmetrizer k X n ≠ 0) :
    ∃ (W : ℕ → C) (a : OperatorFamily W X) (b : OperatorFamily W (Xᘁ : C)),
      CommutingPair a b ∧ ¬ IsNilpotent (scalar k W ((a.product b).pre (η_ X (Xᘁ)))) := by
  let (n : ℕ) : HasLeftDual (space X n) := TruncatedSymmetric.leftDual X n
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

end CatLib
