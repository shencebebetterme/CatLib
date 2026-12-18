/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:07:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedPair

/-! # A mixing constraint at every adjoint stage

The unit actor has no off-diagonal entry. Removing it before applying
Cauchy–Schwarz sharpens the lower bound on the sum of squares. The
two diagonal rows give independent divisibility conditions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

namespace Perron
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "U" n:arg => (univ.filter (· ∈ T n))

def mixingSum (n : ℕ) (x y : I) : ℕ :=
  ∑ a ∈ U n, (fusionMultiplicity ℂ a.rep x.rep y.rep)^2

theorem mixing_cast (n : ℕ) (x y : I) :
    (mixingSum n x y : ℝ) = ∑ a ∈ U n, (N a x y)^2 := by
  simp [mixingSum,N]

theorem mixing_symm (n : ℕ) (x y : I) : mixingSum n x y = mixingSum n y x := by
  apply Nat.cast_injective (R := ℝ)
  rw [mixing_cast,mixing_cast]
  refine sum_equiv (B).dual ?_ ?_
  · intro i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => (closed_stage (B) n).dual h,fun h =>
      (B).dual_involutive i ▸ (closed_stage (B) n).dual h⟩
  intro i _
  exact congrArg (· ^ 2) (dual i x y).symm

theorem pair_partial {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C n x = {x,y}) :
    partialDimension (T n) x x * (f x ^ 2 + f y ^ 2) = mass f (T n) * f x ^ 2 := by
  have h := partial_mass (closed_stage (B) n) x
  have m : mass f (piece C n x) = f x ^ 2 + f y ^ 2 := by
    rw [pair,mass,sum_filter,← add_sum_erase _ _ (mem_univ x),
      sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
    · simp
    intro i hi e
    simp [e,(mem_erase.mp hi).1]
  rw [← m]
  exact h

theorem mixing_bounds {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C n x = {x,y})
    {X Y : ℕ} (hx : partialDimension (T n) x x = X) (hm : mass f (T n) = (X : ℝ) + Y) :
    mixingSum n x y ≤ X ∧ X ∣ Y * mixingSum n x y ∧
      X * Y + mixingSum n x y ≤ (X + Y) * mixingSum n x y ∧
      partialDimension (T n) x y ^ 2 = (X : ℝ) * Y := by
  let R := partialDimension (T n) x y
  let L := mixingSum n x y
  have px := pos x
  have py := pos y
  have bal : (X : ℝ) * f y ^ 2 = Y * f x ^ 2 := by
    have h := pair_partial ne pair
    rw [hx,hm] at h
    linarith
  have ry : R * f y = Y * f x := by
    have eq : mass f (T n) * f x = partialDimension (T n) x x * f x + R * f y := by
      simp only [R,mass,partialDimension,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      linear_combination f a * pair_row x y ne pair a (mem_filter.mp ha).2
    rw [hx,hm] at eq
    linarith
  have rx : R * f x = X * f y := by
    apply mul_right_cancel₀ py.ne'
    linear_combination f x * ry - bal
  have sqr : R ^ 2 = (X : ℝ) * Y := by
    apply mul_right_cancel₀ px.ne'
    linear_combination R * rx + (X : ℝ) * ry
  have low : (L : ℝ) ≤ X := by
    apply (mul_le_mul_iff_left₀ py).mp
    rw [← rx]
    simp only [L,mixing_cast,R,partialDimension,sum_mul]
    refine sum_le_sum fun a ha => ?_
    have bd := pair_row x y ne pair a (mem_filter.mp ha).2
    have h : N a x y * f y ≤ f a * f x :=
      bd.symm ▸ le_add_of_nonneg_left (mul_nonneg (nonneg a x x) px.le)
    calc
      _ = N a x y * (N a x y * f y) := by ring
      _ ≤ N a x y * (f a * f x) := mul_le_mul_of_nonneg_left h (nonneg ..)
      _ = _ := by ring
  refine ⟨by exact_mod_cast low,?_,?_,sqr⟩
  · let A := ∑ a ∈ U n, (fusionMultiplicity ℂ a.rep x.rep x.rep)^2
    have eq : (X : ℝ) * (Y + A) = X * (X : ℝ) + Y * (L : ℝ) := by
      have t : (X : ℝ) * (mass f (T n) + A) = 2 * X * partialDimension (T n) x x + Y * (L : ℝ) := by
        have cast : (A : ℝ) = ∑ a ∈ U n, (N a x x)^2 := by simp [A,N]
        simp only [L,mixing_cast,mass,partialDimension,cast,← sum_add_distrib,mul_sum]
        refine sum_congr rfl fun a ha => ?_
        have row := pair_row x y ne pair a (mem_filter.mp ha).2
        apply mul_right_cancel₀ (sq_pos_of_pos px).ne'
        linear_combination (X : ℝ) * ((f a - N a x x) * f x + N a x y * f y) * row +
          (N a x y)^2 * bal
      rw [hm,hx] at t
      linarith
    have nat : X*(Y+A) = X*X + Y*L := by exact_mod_cast eq
    exact (Nat.dvd_add_right (dvd_mul_right X X)).mp (nat ▸ dvd_mul_right X (Y+A))
  let u : I := fusionUnitClass ℂ
  have hu : (B).basis u = 1 := fusionClassBasis_unit ℂ
  have mem : u ∈ U n := mem_filter.mpr ⟨mem_univ _,(closed_stage (B) n).unit (by rw [← hu]; simp)⟩
  have zero : N u x y = 0 := by
    by_contra h
    exact ne (((B).occurs_unit_left hu _ _).mp ((occurs ..).mpr h))
  have one : f u = 1 := by
    rw [f,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  have cs := sum_mul_sq_le_sq_mul_sq ((U n).erase u) f (fun i => N i x y)
  have r : R = ∑ i ∈ (U n).erase u, f i * N i x y := by
    unfold R
    rw [partialDimension,← add_sum_erase _ _ mem,zero,mul_zero,zero_add]
  have l : (L : ℝ) = ∑ i ∈ (U n).erase u, (N i x y)^2 := by
    rw [show L = mixingSum n x y from rfl,mixing_cast,← add_sum_erase _ _ mem,zero]
    simp
  rw [← r,← l,sqr] at cs
  rw [mass,← add_sum_erase _ _ mem,one,one_pow] at hm
  have res : (X : ℝ)*Y + L ≤ (X+Y : ℝ)*L := by
    rw [← hm,add_mul,one_mul,add_comm]
    exact add_le_add_right cs _
  exact_mod_cast res

end Perron
end CatLib.Frobenius.Tower
