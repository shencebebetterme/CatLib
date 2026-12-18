/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:06:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairBlock
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # The content of the full mixed product

The gcd of the coefficients of x* y is a clearing multiplier for
every mixing actor, independently of the depth of the pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

namespace PairBlock

local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
local notation "N" i:arg j:arg t:arg =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep t) : ℤ)

def signedContent (x y : I) : ℤ := univ.gcd (M (δ x) y)
def content (x y : I) : ℤ := univ.gcd fun i => N (δ x) y i

private theorem clear {ι : Type*} [Fintype ι] (f : ι → ℤ) {b c : ℤ}
    (h : ∀ i, b ∣ f i * c) : b ∣ univ.gcd f * c :=
  ((univ.gcd_mul_right' f c).dvd_iff_dvd_right).mp (dvd_gcd fun i _ => h i)

theorem signed_clear {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C n x = {x,y})
    (ha : a ∈ T n) :
    M a x y ∣ signedContent x y * (M a y y - M a x x) := by
  apply clear
  intro i
  rw [signed_transpose,← signed ne pair ha]
  exact dvd_mul_right _ _

theorem ordinary_clear {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C n x = {x,y})
    (ha : a ∈ T n) :
    N a x y ∣ content x y * (N a y y - N a x x) := by
  apply clear
  intro i
  rw [PrimeOrbit.dual_nat,← ordinary ne pair ha]
  exact dvd_mul_right _ _

theorem signed_mixer {n : ℕ} {x y : I} (pair : piece C n x = {x,y}) :
    ∃ a ∈ T n, M a x y ≠ 0 := by
  by_contra! h
  have e := orbit_product (show y ∈ piece C n x by rw [pair]; simp)
  apply mul_ne_zero ((signed_weights C).nonzero x) ((signed_weights C).nonzero y)
  rw [e,sum_eq_zero,mul_zero]
  exact fun a ha => by rw [h a (mem_filter.mp ha).2,Int.cast_zero,zero_mul]

theorem of_signed_content (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (dvd : signedContent x y ∣ (g : ℤ)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨a,ha,nz⟩ := signed_mixer pair
  exact pair_graded_quotient s ne pair ha nz
    ((signed_clear ne pair ha).trans (mul_dvd_mul dvd (dvd_refl _)))

theorem of_content (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (dvd : content x y ∣ (g : ℤ)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨a,ha,mix⟩ := (show y ∈ piece C (n+1) x by rw [pair]; simp)
  exact of_ordinary_crossing p hs s ne pair ha mix
    ((ordinary_clear ne pair ha).trans (mul_dvd_mul dvd (dvd_refl _)))

end PairBlock
end CatLib.Frobenius.Tower
