/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeChains

/-! # Insertion is a map of Hochschild complexes

The noncyclic faces are computed recursively by adjoining a final tensor
factor. On a decomposable invariant, the pivotal rotation of that last
factor is the ordinary flip.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B]
local notation "P" => Bimod.regular (Mon.mk B)
local notation "W" => ordinaryChains B
local notation "R" => (𝟙_ (Ind C) ⟶ B)
local notation "i" => insertChains B

theorem insertChains_left (n : ℕ) (a : R) (x : W n) :
    i n (ordinaryLeft B n (a ⊗ₜ[ℂ] x)) = pair a (i n x) ≫ (word B P n).actLeft := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change W n ⊗[ℂ] R at x
    induction x using TensorProduct.inductionOn with
    | tmul x b =>
      change i (n+1) ((ordinaryLeft B n (a ⊗ₜ[ℂ] x)) ⊗ₜ[ℂ] b) =
        pair a (i (n+1) (x ⊗ₜ[ℂ] b)) ≫ extend B (word B P n).actLeft
      rw [insertChains_tmul, insertChains_tmul, ih, extend_pair]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add]
      simp only [pair, MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
        Preadditive.add_comp]

theorem insertChains_right (n : ℕ) (x : W (n+1)) (b : R) :
    i (n+1) (invRight B ℂ (W n) (x ⊗ₜ[ℂ] b)) =
      pair (i (n+1) x) b ≫ right B (word B P n).X := by
  change W n ⊗[ℂ] R at x
  induction x using TensorProduct.inductionOn with
  | tmul x a =>
    change i (n+1) (x ⊗ₜ[ℂ] invMul B a b) = _
    rw [insertChains_tmul, insertChains_tmul, right_pair]
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add]
    simp only [pair, tensorHom_def', MonoidalPreadditive.add_whiskerRight,
      Preadditive.comp_add, Preadditive.add_comp]

theorem insertChains_adjacent (n : ℕ) (x : W (n+1)) :
    i n (ordinaryAdjacent B n x) = i (n+1) x ≫ (d B P n).hom := by
  induction n with
  | zero =>
    rw [d_zero]
    change R ⊗[ℂ] R at x
    induction x using TensorProduct.inductionOn with
    | tmul x b => rw [insertChains_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Preadditive.add_comp]
  | succ n ih =>
    change W (n+1) ⊗[ℂ] R at x
    induction x using TensorProduct.inductionOn with
    | tmul x b =>
      have h : (d B P (n+1)).hom = ((stepFunctor B).map (d B P n)).hom +
          (-1 : ℤ) ^ (n+1) • (last B (word B P (n+1))).hom := by rw [d_succ]; rfl
      have e : ordinaryAdjacent B (n+1) (x ⊗ₜ[ℂ] b) =
          ordinaryAdjacent B n x ⊗ₜ[ℂ] b +
          (-1 : ℤ) ^ (n+1) • invRight B ℂ (W n) (x ⊗ₜ[ℂ] b) := by
        change appendAdjacent B (W n) n (ordinaryAdjacent B n) (x ⊗ₜ[ℂ] b) = _
        rw [appendAdjacent, LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
          LinearMap.id_apply]
        rfl
      rw [e, map_add, map_zsmul, insertChains_tmul, insertChains_right, ih,
        insertChains_tmul, h, Preadditive.comp_add, Preadditive.comp_zsmul]
      exact congrArg₂ (· + ·) (pair_left (i (n+1) x) b (d B P n).hom).symm rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Preadditive.add_comp]

variable (p : Rotation ℂ (Ind C))

theorem insertChains_boundary (n : ℕ) (x : W (n+1)) :
    i n (ordinaryBoundary B n x) = boundary B p P n (i (n+1) x) := by
  change W n ⊗[ℂ] R at x
  induction x using TensorProduct.inductionOn with
  | tmul x b =>
    rw [ordinaryBoundary, appendCyclic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul,
      insertChains_adjacent, boundary_apply, Rotation.cyclic_apply, insertChains_tmul, p.onPair]
    exact congrArg (_ + ·) (congrArg ((-1 : ℤ) ^ (n+1) • ·) (insertChains_left B n b x))
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end CatLib.Frobenius.Hochschild.Bar
