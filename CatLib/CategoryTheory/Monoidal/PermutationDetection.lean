/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:23:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PermutationDiagonal

/-! # Detecting permutation coefficients by orthogonal idempotents

A family of n orthogonal idempotents on X with a nonzero tensor
product detects every linear combination of the n! permutation maps.
In particular, no nonzero Schur projector of degree n can vanish on X.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorPermutation
open CategoryTheory MonoidalCategory BraidedCategory Equiv InvolutiveCrossing AlternatingPower
open AdjacentRelations
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X : C} {n : ℕ}
open scoped MonoidAlgebra
open Limits
variable [Preadditive C] [MonoidalPreadditive C]

/-- The matching diagonal kills every nontrivial permutation. -/
theorem diagonal_permutation (f : Fin n → (X ⟶ X))
    (orth : ∀ i j, i ≠ j → f i ≫ f j = 0) (σ : Perm (Fin n)) (h : σ ≠ 1) :
    diagonal X n f ≫ (permutation X n σ).asHom ≫ diagonal X n f = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, σ j ≠ j := by
    by_contra! z
    exact h (Equiv.ext z)
  rw [permutation_diagonal, ← Category.assoc, diagonal_comp,
    diagonal_zero _ j (orth j _ hj.symm), zero_comp]

variable (k : Type*) [Field k] [Linear k C] {ι : Type*}

/-- Compressing the group algebra action to the diagonal reads the
coefficient of the identity. -/
theorem diagonal_coefficient (l : ι ≃ Fin n) (f : Fin n → (X ⟶ X))
    (idem : ∀ i, f i ≫ f i = f i) (orth : ∀ i j, i ≠ j → f i ≫ f j = 0)
    (a : k[Perm ι]) :
    diagonal X n f ≫ (action k X l a).asHom ≫ diagonal X n f =
      a.coeff 1 • diagonal X n f := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b h j =>
    rw [map_add, End.add_asHom, Preadditive.add_comp, Preadditive.comp_add, h, j]
    simp [add_smul]
  | single σ c =>
    rw [show (MonoidAlgebra.single σ c).coeff 1 = if σ = 1 then c else 0 from Finsupp.single_apply, MonoidAlgebra.single_eq_algebraMap_mul_of,
      ← Algebra.smul_def, map_smul, action_of, End.smul_asHom, Linear.smul_comp, Linear.comp_smul]
    by_cases e : σ = 1
    · subst σ
      have h : l.permCongr 1 = 1 := map_one l.permCongrHom
      rw [h,map_one,End.one_asHom,Category.id_comp,diagonal_comp]
      simp only [idem,ite_true]
    · have q : l.permCongr σ ≠ 1 := by
        intro h
        exact e (l.permCongr.injective (h.trans (map_one l.permCongrHom).symm))
      rw [diagonal_permutation f orth _ q, smul_zero, ite_eq_right e, zero_smul]

/-- Enough summands imply faithfulness of the permutation algebra action. -/
theorem action_injective (l : ι ≃ Fin n) (f : Fin n → (X ⟶ X))
    (idem : ∀ i, f i ≫ f i = f i) (orth : ∀ i j, i ≠ j → f i ≫ f j = 0)
    (nz : diagonal X n f ≠ 0) : Function.Injective (action k X l) := by
  intro a b h
  ext σ
  have e := congrArg (fun z => diagonal X n f ≫ z.asHom ≫ diagonal X n f)
    (show action k X l (a * MonoidAlgebra.single σ⁻¹ 1) =
      action k X l (b * MonoidAlgebra.single σ⁻¹ 1) by rw [map_mul,map_mul,h])
  rw [diagonal_coefficient k l f idem orth,diagonal_coefficient k l f idem orth,
    MonoidAlgebra.coeff_mul_single_apply,MonoidAlgebra.coeff_mul_single_apply,inv_inv,
    one_mul, mul_one, mul_one] at e
  by_contra d
  have h' : a.coeff σ - b.coeff σ ≠ 0 := sub_ne_zero.mpr d
  have z := congrArg (fun v => (a.coeff σ - b.coeff σ)⁻¹ • v)
    (show (a.coeff σ - b.coeff σ) • diagonal X n f = 0 by rw [sub_smul,e,sub_self])
  exact nz (by simpa only [inv_smul_smul₀ h',smul_zero] using z)

end CatLib.TensorPermutation
