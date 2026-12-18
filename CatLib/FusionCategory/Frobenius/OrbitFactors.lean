/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:11:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitStabilizer
public import CatLib.FusionCategory.Frobenius.SignedOrbitTrace

/-! # Two arithmetic factors of an adjoint orbit

Write k for the product of splitting numbers on the path down to the
orbit and h for the product of stabilizer orders. If T is the acting
stage, the orbit mass is h D_T and the ambient dimension is k h D_T.
Moreover h divides every product of two signed dimensions in that orbit.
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
local notation "d" => IntrinsicSphericalization.simpleDimension C

local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "h" => relativeMass (B) (hu)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)

theorem weight_relative (x : I) (n : ℕ) :
    weight C n x = (h x n : ℂ) * mass d (T n) :=
  relative_mass (hu) (signed_weights C) (simpleDimension_dual C) x n

theorem index_weight (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I) (n : ℕ) :
    categoricalDimOfIso ℂ s = (k x n : ℂ) * weight C n x :=
  (intrinsicDimension_eq_sum C s).trans (index_mass (hu) (signed_weights C) x n)

theorem mass_stage_ne_zero (n : ℕ) : mass d (T n) ≠ 0 := by
  let s := simpleDoubleDualIso (C := C) ℂ
  intro zero
  apply categoricalDimOfIso_ne_zero ℂ s
  rw [index_weight s (fusionUnitClass ℂ) n,weight_relative,zero,mul_zero,mul_zero]

theorem orbit_product {x y : I} {n : ℕ} (hy : y ∈ piece C n x) :
    d x * d y = (h x n : ℂ) *
      ∑ a ∈ univ.filter (· ∈ T n), (M a x y : ℂ) * d a := by
  let S := ClosedSimpleClasses.generated ℂ (T n)
  have eq : T n = S.mem := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  have hx : y ∈ orbit (B) S.mem x := by rw [← eq]; exact hy
  have val := OrbitProjector.signed_product S x y hx
  have w : mass d (orbit (B) S.mem x) = (h x n : ℂ) * mass d (T n) := by
    rw [← eq]; exact weight_relative x n
  rw [w] at val
  apply mul_left_cancel₀ (mass_stage_ne_zero (C := C) n)
  have e : univ.filter S.mem = univ.filter (· ∈ T n) := by
    ext i
    rw [mem_filter,mem_filter,eq]
    rfl
  rw [e,← eq] at val
  linear_combination -val

theorem orbit_product_integral {x y : I} {n : ℕ} (hy : y ∈ piece C n x) :
    IsIntegral ℤ (d x * d y / (h x n : ℂ)) := by
  have ne : (h x n : ℂ) ≠ 0 := left_ne_zero_of_mul
    ((orbit_product hy).symm.trans_ne (mul_ne_zero ((signed_weights C).nonzero x)
      ((signed_weights C).nonzero y)))
  rw [orbit_product hy,mul_div_cancel_left₀ _ ne]
  exact IsIntegral.sum _ fun a _ => (isIntegral_intCast _).mul (dim_integral C a)

theorem norm_factor (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I) (n : ℕ) :
    IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (h x n : ℂ)) := by
  rw [norm_eq C s,sq]
  exact orbit_product_integral (self_mem (B) (hu) (closed_stage (B) n) x)

/-- Scale the target by t. One orbit supplies the sum of squares, a
possibly different orbit supplies the second integer factor. Each
coordinate may use its own denominator. -/
theorem indexed_sum (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x y z : I) (n r : ℕ) (t : ℤ)
    (clear : ∀ i ∈ piece C n y, ∃ m : ℤ, m ^ 2 ∣ t * k y n * k z r ∧
      IsIntegral ℤ ((m : ℂ) * (d i / d x))) :
    IsIntegral ℤ ((t : ℂ) * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) := by
  have norm : IsIntegral ℤ (((t : ℂ) * k y n * k z r) * (weight C n y / d x ^ 2)) := by
    rw [weight,mass,sum_div,mul_sum]
    apply IsIntegral.sum
    intro i hi
    obtain ⟨m,⟨b,hb⟩,ok⟩ := clear i (mem_filter.mp hi).2
    have coeff : (t : ℂ) * k y n * k z r = (m : ℂ)^2 * b := by exact_mod_cast hb
    rw [coeff,← div_pow,mul_right_comm,← mul_pow]
    exact (ok.pow 2).mul (isIntegral_intCast b)
  have stage : IsIntegral ℤ (weight C r z) :=
    IsIntegral.sum _ fun i _ => (dim_integral C i).pow 2
  have eq : (t : ℂ) * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) =
      ((t : ℂ) * k y n * k z r) * (weight C n y / d x ^ 2) * weight C r z := by
    rw [sq,norm_eq C s]
    nth_rw 1 [index_weight s y n]
    rw [index_weight s z r]
    ring
  rw [eq]
  exact norm.mul stage

/-- The stabilizer product converts the index at x into the index
at the tensor unit. -/
theorem stage_index (x : I) (n : ℕ) :
    k (fusionUnitClass ℂ) n = k x n * h x n := by
  let s := simpleDoubleDualIso (C := C) ℂ
  have e := (index_weight s (fusionUnitClass ℂ) n).symm.trans (index_weight s x n)
  rw [weight_relative x n,weight,unit_piece,← mul_assoc] at e
  exact_mod_cast mul_right_cancel₀ (mass_stage_ne_zero (C := C) n) e

/-- Any common denominator whose square divides the integer k²h can
be absorbed. The ratios may be taken to a label outside the orbit. -/
theorem of_orbit_denominator (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x y : I) (n : ℕ) {m : ℕ} (clear : ∀ i ∈ piece C n y, IsIntegral ℤ ((m : ℂ) * (d i / d x)))
    (absorb : m ^ 2 ∣ (k y n) ^ 2 * h y n) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  have div : (m : ℤ)^2 ∣ (1 : ℤ) * k y n * k (fusionUnitClass ℂ) n := by
    rw [stage_index y n,one_mul,Nat.cast_mul,← mul_assoc,← sq]
    exact_mod_cast absorb
  simpa only [Int.cast_one,one_mul] using indexed_sum s x y (fusionUnitClass ℂ) n n 1
    (fun i hi => ⟨m,div,by simpa only [Int.cast_natCast] using clear i hi⟩)

/-- An indexed two-label test with any one signed mixing actor. -/
theorem pair_index_quotient (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y a : I} {n m : ℕ} (ne : x ≠ y) (pair : piece C n x = {x,y})
    (ha : a ∈ T n) (mix : M a x y ≠ 0)
    (clear : M a x y ∣ (m : ℤ) * (M a y y - M a x x))
    (absorb : m ^ 2 ∣ (k x n) ^ 2 * h x n) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_orbit_denominator s x x n _ absorb
  intro i hi
  rw [pair] at hi
  rcases (show i = x ∨ i = y from hi) with rfl | rfl
  · rw [div_self ((signed_weights C).nonzero _),mul_one]
    exact isIntegral_natCast _
  obtain ⟨b,hb⟩ := clear
  have rel := (two_label_equation ne pair ha).2
  rw [← Int.cast_sub] at rel
  simpa only [Int.cast_natCast] using two_label_scaled_integral mix rel hb

end CatLib.Frobenius.Tower
