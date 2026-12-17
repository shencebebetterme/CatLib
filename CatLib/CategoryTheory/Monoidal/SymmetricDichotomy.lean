/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.VanishingPowers
public import CatLib.CategoryTheory.Monoidal.AlternatingPower
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # A nonzero dualizable object has arbitrarily large symmetric
or arbitrarily large alternating powers

This is the vanishing step of Deligne, *Catégories tensorielles* (2002),
Proposition 2.9. The proof works in the categories of modules appearing
after extension of scalars, where only the object in question needs to
be dualizable.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits AlternatingPower InvolutiveCrossing
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- Inserting a coevaluation retracts one tensor factor off two.
No cancellation of tensor products or nonzero dimensions is required. -/
theorem isZero_tensor_of_tensor_twice {X Y : C} [HasRightDual X]
    (h : IsZero ((Y ⊗ X) ⊗ X)) : IsZero (Y ⊗ X) := by
  let e : Y ⊗ ((X ⊗ Xᘁ) ⊗ X) ≅ ((Y ⊗ X) ⊗ X) ⊗ Xᘁ :=
    (Iso.refl Y ⊗ᵢ ((α_ X Xᘁ X) ≪≫ (Iso.refl X ⊗ᵢ β_ Xᘁ X) ≪≫ (α_ X X Xᘁ).symm)) ≪≫
      (α_ Y (X ⊗ X) Xᘁ).symm ≪≫ ((α_ Y X X).symm ⊗ᵢ Iso.refl Xᘁ)
  have z : IsZero (Y ⊗ ((X ⊗ Xᘁ) ⊗ X)) :=
    ((tensorRight Xᘁ).map_isZero h).of_iso e
  have eq : Y ◁ (λ_ X).hom ≫ Y ◁ (ρ_ X).inv = 0 := by
    rw [← whiskerLeft_comp, ← ExactPairing.evaluation_coevaluation X Xᘁ, whiskerLeft_comp,
      z.eq_of_tgt (Y ◁ (η_ X Xᘁ ▷ X)) 0, zero_comp]
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (Y ◁ (λ_ X).hom)).mp
  apply (cancel_mono (Y ◁ (ρ_ X).inv)).mp
  rw [Category.comp_id, eq, comp_zero, zero_comp]

/-- A dualizable object cannot be nonzero and tensor nilpotent. -/
theorem isZero_of_tensorPower_isZero {X : C} [HasRightDual X] (n : ℕ)
    (h : IsZero (obj X (n+1))) : IsZero X := by
  induction n with
  | zero => exact h.of_iso (λ_ X).symm
  | succ n ih => exact ih (isZero_tensor_of_tensor_twice (Y := obj X n) (X := X) h)

variable (k : Type*) [Field k] [CharZero k] [Linear k C]

/-- Simultaneous vanishing in any two positive degrees implies vanishing
of the original dualizable object. -/
theorem isZero_of_symmetrizer_antisymmetrizer {X : C} [HasRightDual X] {n m : ℕ}
    (p : symmetrizer k X (n+1) = 0) (q : antisymmetrizer k X (m+1) = 0) :
    IsZero X :=
  isZero_of_tensorPower_isZero (n*m)
    ((tensorCrossing X).isZero_of_projectors (𝟙_ C) k (Nat.lt_succ_self _) p q)

/-- Deligne's dichotomy for a nonzero remainder in the splitting process. -/
theorem symmetrizer_or_antisymmetrizer {X : C} [HasRightDual X] (h : ¬ IsZero X) :
    (∀ n, symmetrizer k X n ≠ 0) ∨ (∀ n, antisymmetrizer k X n ≠ 0) := by
  have unit : 𝟙 (𝟙_ C) ≠ 0 := by
    intro e
    exact h (((tensorRight X).map_isZero ((IsZero.iff_id_eq_zero _).mpr e)).of_iso
      (λ_ X).symm)
  by_contra! bad
  obtain ⟨⟨n,hn⟩,⟨m,hm⟩⟩ := bad
  cases n with
  | zero => exact unit (by simpa [symmetrizer,projector,InvolutiveCrossing.sum] using hn)
  | succ n =>
    cases m with
    | zero => exact unit (by simpa [antisymmetrizer,projector,InvolutiveCrossing.sum] using hm)
    | succ m => exact h (isZero_of_symmetrizer_antisymmetrizer k hn hm)

end CatLib
