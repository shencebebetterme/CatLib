/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:20:39 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Unitary

/-! # Verlinde formula for the fermionic quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

variable (B : Sector r)

/-- Multiplicity of the orbit of the output, on any three lifts. -/
def coeff (i j k : L) : ℕ :=
  fusionMultiplicity ℂ i.rep j.rep k.rep +
  fusionMultiplicity ℂ i.rep j.rep (B.flip k).rep

theorem sum_all (i j k : L) :
    ∑ a : L, S i a * S j a * conj (S k a) / d a = (B.coeff i j k : ℂ) * D := by
  let N (l : L) : ℂ := fusionMultiplicity ℂ i.rep j.rep l.rep
  have e (l : L) : B.flip l = k ↔ l = B.flip k := by
    exact ⟨fun h => (B.twice l).symm.trans (congrArg B.flip h), fun h =>
      (congrArg B.flip h).trans (B.twice k)⟩
  calc
    _ = ∑ l : L, N l * ∑ a : L, S l a * conj (S k a) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sMatrix_swap r j a, sMatrix_product, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by
        dsimp only [N]
        field_simp [ribbonSimpleDimension_ne_zero r a]
    _ = _ := by
      simp only [B.orthogonal, e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, coeff, Nat.cast_add, add_mul, N]

/-- The sum uses one label per orbit. The vacuum row is the dimension
function divided by the same scale as every other row. -/
theorem verlinde (i j k : B.Label) :
    (B.coeff i.val j.val k.val : ℂ) = ∑ a : B.Label,
      B.normalized i a * B.normalized j a * conj (B.normalized k a) /
        (d a.val / B.scale) := by
  have h := B.doubled (fun a => S i.val a * S j.val a * conj (S k.val a) / d a)
    (by intro a; simp only [B.right, B.dimension])
  rw [B.sum_all, B.scale_sq] at h
  apply mul_right_cancel₀ (show (2 : ℂ) * B.scale ^ 2 ≠ 0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 B.scale_ne))
  rw [h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [normalized, Matrix.of_apply, map_div₀, B.scale_real]
  field_simp [B.scale_ne, ribbonSimpleDimension_ne_zero r a.val]

theorem change_lifts (i j k x y z : L) (hi : x = i ∨ x = B.flip i)
    (hj : y = j ∨ y = B.flip j) (hk : z = k ∨ z = B.flip k) :
    B.coeff x y z = B.coeff i j k := by
  apply Nat.cast_injective (R := ℂ)
  apply mul_right_cancel₀ (show D ≠ 0 by rw [B.scale_sq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 B.scale_ne))
  rw [← B.sum_all, ← B.sum_all]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [B.left]

end CatLib.Fermionic.Sector
