/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:53:28 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.BlockRank
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Recovering the rank from the vacuum row

The first row of the modular relation controls all diagonal entries for
separate twists, and all row sums when the vacuum column is constant.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Gram entries of the branches as an ordinary matrix over the complex numbers. -/
def gram (P : I → C) : Matrix I I ℂ :=
  Matrix.of fun i j => (Module.finrank ℂ (P i ⟶ P j) : ℂ)

/-- Distinct eigenvalues of a natural transformation separate the supports. -/
theorem hom_zero_of_scalar_ne (t : 𝟭 C ⟶ 𝟭 C) {X Y : C} {a b : ℂ}
    (hx : t.app X = a • 𝟙 X) (hy : t.app Y = b • 𝟙 Y) (ne : a ≠ b) :
    Module.finrank ℂ (X ⟶ Y) = 0 := by
  have z (f : X ⟶ Y) : f = 0 := by
    have n := t.naturality f
    rw [hx,hy] at n
    change f ≫ (b • 𝟙 Y) = (a • 𝟙 X) ≫ f at n
    rw [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp] at n
    exact (smul_eq_zero.mp (show (a - b) • f = 0 by rw [sub_smul,n,sub_self])).resolve_left
      (sub_ne_zero.mpr ne)
  let : Subsingleton (X ⟶ Y) := ⟨fun f g => (z f).trans (z g).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- If no two twists coincide, all squared column norms equal the vacuum norm. -/
theorem norm_eq_of_separate (P : I → C) (u : I) (S : Matrix I I ℂ)
    (comm : S * gram P = gram P * S) (nz : ∀ i, S i u ≠ 0)
    (sep : ∀ i j, i ≠ j → Module.finrank ℂ (P i ⟶ P j) = 0) (i : I) :
    Module.finrank ℂ (P i ⟶ P i) = Module.finrank ℂ (P u ⟶ P u) := by
  have e := congrArg (fun W : Matrix I I ℂ => W i u) comm
  dsimp only [Matrix.mul_apply,gram, Matrix.of_apply] at e
  rw [Finset.sum_eq_single u, Finset.sum_eq_single i] at e
  · rw [mul_comm] at e
    exact_mod_cast mul_right_cancel₀ (nz i) e.symm
  · intro j _ h
    rw [sep i j h.symm,Nat.cast_zero,zero_mul]
  · simp
  · intro j _ h
    rw [sep j u h,Nat.cast_zero,mul_zero]
  · simp

/-- For pointed local modules the rows of the Gram matrix have equal sums,
even if two nonidentity sectors have the same twist. -/
theorem row_sum_eq (P : I → C) (u : I) (S : Matrix I I ℂ)
    (comm : S * gram P = gram P * S) (nz : S u u ≠ 0)
    (col : ∀ i, S i u = S u u)
    (sep : ∀ i, i ≠ u → Module.finrank ℂ (P i ⟶ P u) = 0) (i : I) :
    ∑ j, Module.finrank ℂ (P i ⟶ P j) = Module.finrank ℂ (P u ⟶ P u) := by
  have e := congrArg (fun W : Matrix I I ℂ => W i u) comm
  dsimp only [Matrix.mul_apply,gram, Matrix.of_apply] at e
  rw [Finset.sum_eq_single u] at e
  · simp only [col, ← Finset.sum_mul] at e
    rw [mul_comm] at e
    exact_mod_cast mul_right_cancel₀ nz e.symm
  · intro j _ h
    rw [sep j h,Nat.cast_zero,mul_zero]
  · simp

open Witt in
/-- A general rank formula with a constant weight on each row of the
left Gram matrix wherever the right one has support. -/
theorem weighted_rank {X M D : Witt.Model ℂ} (p : Product X M D)
    {A : D.C} [MonObj A] (lag : IsLagrangianAlgebra ℂ A)
    (H : I → X.C) (P : I → M.C)
    (blocks : A ≅ ⨁ fun i => p.F.obj (H i) ⊗ p.G.obj (P i))
    (d : I → ℕ) (x : ℕ)
    (weight : ∀ i j, Module.finrank ℂ (P i ⟶ P j) ≠ 0 →
      Module.finrank ℂ (H i ⟶ H j) = d i)
    (rows : ∀ i, ∑ j, Module.finrank ℂ (P i ⟶ P j) = x) :
    Nat.card (SimpleClass (RightModules A)) = (∑ i, d i) * x := by
  rw [p.lagrangian_rank lag H P blocks, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rows i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Module.finrank ℂ (P i ⟶ P j) = 0
  · rw [h,mul_zero,mul_zero]
  rw [weight i j h]

end CatLib.ModularHeight
