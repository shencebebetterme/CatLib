/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:00:00 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SymmetrizerOpposite
public import CatLib.CategoryTheory.Monoidal.SymmetricOperators
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Truncations of the symmetric tensor algebra

On `W = ⨁ i ≤ n, X^⊗i`, creation appends a strand and projects to the
symmetric summand. The dual operation separates the last strand. Neither
splittings nor infinite sums are required. Iterating `z ↦ l ≫ (z ▷ X) ≫ r`
on `𝟙 W` detects the top symmetric summand.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits InvolutiveCrossing
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C]
  (k : Type*) [Field k] [CharZero k] [Linear k C] [MonoidalLinear k C] (X : C)

/-- Absorption of symmetrization on all but the last factor. -/
@[reassoc] theorem symmetrizer_absorb (n : ℕ) :
    symmetrizer k X (n+1) ≫ symmetrizer k X n ▷ X = symmetrizer k X (n+1) := by
  let s := tensorCrossing X
  have e := s.comp_sum (𝟙_ C) (tensorRight X) n (symmetrizer k X (n+1))
    (fun g h => s.projector_fixed _ _ _ _ (.next h))
  change symmetrizer k X (n+1) ≫ s.sum _ n ▷ X = _ at e
  have nz : (n.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change _ ≫ ((n.factorial : k)⁻¹ • s.sum (𝟙_ C) n) ▷ X = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, e, ← Nat.cast_smul_eq_nsmul k,
    inv_smul_smul₀ nz]

/-- The dual absorption identity, on the input side of the projector. -/
theorem absorb_symmetrizer (n : ℕ) :
    symmetrizer k X n ▷ X ≫ symmetrizer k X (n+1) = symmetrizer k X (n+1) := by
  let s := tensorCrossing X
  have nz (m : ℕ) : (m.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have e := s.sum_comp (𝟙_ C) (tensorRight X) n (symmetrizer k X (n+1))
    (fun g h => s.fixed_projector _ _ _ (nz _) _ (.next h))
  change s.sum _ n ▷ X ≫ symmetrizer k X (n+1) = _ at e
  change ((n.factorial : k)⁻¹ • s.sum (𝟙_ C) n) ▷ X ≫ _ = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, e, ← Nat.cast_smul_eq_nsmul k,
    inv_smul_smul₀ (nz _)]

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
@[reassoc] theorem rightSwap_natural {V W : C} (f : V ⟶ W) :
    (f ▷ X) ▷ X ≫ rightSwap X W = rightSwap X V ≫ (f ▷ X) ▷ X :=
  (tensorCrossing X).natural f

namespace TruncatedSymmetric

variable [HasFiniteBiproducts C] (n : ℕ)

/-- The graded pieces for degrees `0,…,n`, before projection. -/
abbrev piece (j : Fin (n+1)) : C := power (tensorRight X) (𝟙_ C) j.val

/-- The finite tensor space `𝟙 ⊞ X ⊞ ⋯ ⊞ X^⊗n`. -/
abbrev space : C := ⨁ piece X n

/-- Decrease the internal degree by one and emit one copy of `X`. -/
def lower : space X n ⟶ space X n ⊗ X :=
  biproduct.desc (f := piece X n) fun j =>
    match j with
    | ⟨0,_⟩ => 0
    | ⟨i+1,h⟩ => symmetrizer k X (i+1) ≫ (biproduct.ι (piece X n) ⟨i, by omega⟩) ▷ X

/-- Append a strand, projecting to its symmetric part. -/
def raise : space X n ⊗ X ⟶ space X n :=
  biproduct.lift (f := piece X n) fun j =>
    match j with
    | ⟨0,_⟩ => 0
    | ⟨i+1,h⟩ => (biproduct.π (piece X n) ⟨i, by omega⟩) ▷ X ≫ symmetrizer k X (i+1)

section Components
omit [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
@[reassoc] theorem ι_lower_zero :
    biproduct.ι (piece X n) ⟨0, by omega⟩ ≫ lower k X n = 0 := by rw [lower, biproduct.ι_desc]

@[reassoc] theorem raise_π_zero :
    raise k X n ≫ biproduct.π (piece X n) ⟨0, by omega⟩ = 0 := by rw [raise, biproduct.lift_π]

@[reassoc] theorem ι_lower (i : ℕ) (h : i+1 < n+1) :
    biproduct.ι (piece X n) ⟨i+1,h⟩ ≫ lower k X n =
      symmetrizer k X (i+1) ≫ (biproduct.ι (piece X n) ⟨i, by omega⟩) ▷ X := by
  rw [lower, biproduct.ι_desc]

@[reassoc] theorem raise_π (i : ℕ) (h : i+1 < n+1) :
    raise k X n ≫ biproduct.π (piece X n) ⟨i+1,h⟩ =
      (biproduct.π (piece X n) ⟨i, by omega⟩) ▷ X ≫ symmetrizer k X (i+1) := by
  rw [raise, biproduct.lift_π]

end Components

/-- Emitting two strands makes a symmetric pair. -/
theorem lower_comm :
    lower k X n ≫ lower k X n ▷ X ≫ rightSwap X (space X n) =
      lower k X n ≫ lower k X n ▷ X := by
  apply biproduct.hom_ext'
  rintro ⟨_ | _ | i, h⟩
  · simp only [ι_lower_zero_assoc, zero_comp]
  · rw [ι_lower_assoc, ← Category.assoc _ (lower k X n ▷ X), ← comp_whiskerRight,
      ι_lower_zero, ι_lower_assoc, ← comp_whiskerRight, ι_lower_zero]
    simp
  · rw [ι_lower_assoc, ι_lower_assoc, ← Category.assoc _ (lower k X n ▷ X),
      ← comp_whiskerRight, ι_lower, comp_whiskerRight]
    simp only [Category.assoc, symmetrizer_absorb_assoc]
    have e : symmetrizer k X (i+2) ≫ rightSwap X (piece X n ⟨i, by omega⟩) =
        symmetrizer k X (i+2) :=
      (tensorCrossing X).projector_fixed _ _ _ _ (.head i)
    rw [rightSwap_natural, ← Category.assoc, e]

/-- The order of the last two creations does not matter. -/
theorem raise_comm : OperatorsCommute (raise k X n) (raise k X n) := by
  rw [operatorsCommute_self_iff]
  apply biproduct.hom_ext
  rintro ⟨_ | _ | i, h⟩
  · simp only [Category.assoc, raise_π_zero, comp_zero]
  · simp only [Category.assoc, raise_π, ← comp_whiskerRight_assoc, raise_π_zero]
    simp
  · simp only [Category.assoc, raise_π, ← comp_whiskerRight_assoc]
    rw [comp_whiskerRight, Category.assoc, absorb_symmetrizer, ← rightSwap_natural_assoc]
    have e : rightSwap X (piece X n ⟨i, by omega⟩) ≫ symmetrizer k X (i+2) =
        symmetrizer k X (i+2) :=
      (tensorCrossing X).fixed_projector _ _ _ (by exact_mod_cast Nat.factorial_ne_zero _) _ (.head i)
    rw [e]

/-- Simultaneously create and remove one strand on either side of `z`. -/
def step (z : space X n ⟶ space X n) : space X n ⟶ space X n :=
  lower k X n ≫ z ▷ X ≫ raise k X n

/-- The degree `i` diagonal block of the `i`-th iterate is the full symmetrizer. -/
theorem diagonal (i : ℕ) (h : i < n+1) :
    biproduct.ι (piece X n) ⟨i,h⟩ ≫ (step k X n)^[i] (𝟙 _) ≫
      biproduct.π (piece X n) ⟨i,h⟩ = symmetrizer k X i := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply, Category.id_comp, biproduct.ι_π_self,
      symmetrizer, projector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      InvolutiveCrossing.sum]
  | succ i ih =>
    rw [Function.iterate_succ_apply', step, Category.assoc, Category.assoc, ι_lower_assoc,
      raise_π, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, ih (by omega),
      ← Category.assoc, symmetrizer_absorb]
    exact (tensorCrossing X).projector_idempotent _ _ _

/-- The pairing operator is not annihilated by `tⁿ` if `Symⁿ X ≠ 0`. -/
theorem iterate_ne_zero (h : symmetrizer k X n ≠ 0) :
    (step k X n)^[n] (𝟙 _) ≠ 0 := by
  intro e
  apply h
  rw [← diagonal k X n n (by omega), e, zero_comp, comp_zero]

end TruncatedSymmetric
end CatLib
