/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:05:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossOrbit
public import CatLib.FusionCategory.Frobenius.IntegralActor

/-! # Compressing arbitrary right multiplication to a left orbit

The compressed right action need not be a representation. Nevertheless
it commutes with the left action on the orbit, which forces a common
quadratic relation on all coefficients of three simple products.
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

private theorem on_pair {K : Type*} [Ring K] {x y : I} (ne : x ≠ y)
    (F : I → K) (support : ∀ i, F i ≠ 0 → i = x ∨ i = y) :
    ∑ i, F i = F x + F y := by
  rw [← add_sum_erase _ _ (mem_univ x),sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
  intro i hi e
  by_contra nz
  exact (support i nz).elim (mem_erase.mp hi).1 e

/-- No support condition on z is needed. -/
theorem right_relation {K : Type*} [CommRing K] (F : I → I → I → K)
    (support : ∀ i j z, F i j z ≠ 0 → (B).Occurs i j z)
    (assoc : ∀ a i z j, ∑ t, F a i t * F t z j = ∑ t, F i z t * F a t j)
    {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C n x = {x,y})
    (ha : a ∈ T n) (z : I) :
    F a x y * (F y z y - F x z x) = F x z y * (F a y y - F a x x) := by
  have e := assoc a x z y
  have hy : y ∈ piece C n x := by rw [pair]; simp
  have only (i : I) (h : i ∈ piece C n x) : i = x ∨ i = y := by rwa [pair] at h
  rw [on_pair ne _ (fun i h => only i ⟨a,ha,support _ _ _ (left_ne_zero_of_mul h)⟩),
    on_pair ne _ (fun i h => only i (trans (B) (closed_stage (B) n) hy
      (back (B) (closed_stage (B) n) ⟨a,ha,support _ _ _ (right_ne_zero_of_mul h)⟩)))] at e
  linear_combination e

theorem signed {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C n x = {x,y})
    (ha : a ∈ T n) (z : I) :
    M a x y * (M y z y - M x z x) = M x z y * (M a y y - M a x x) :=
  right_relation (M) (fun i j t h => (signed_weights C).support i j t (by exact_mod_cast h))
    (signedCoefficient_assoc C) ne pair ha z

local notation "N" i:arg j:arg t:arg =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep t) : ℤ)

theorem ordinary {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C n x = {x,y})
    (ha : a ∈ T n) (z : I) :
    N a x y * (N y z y - N x z x) = N x z y * (N a y y - N a x x) := by
  have h := right_relation Perron.N (fun i j t => (Perron.occurs i j t).mpr)
    Perron.assoc ne pair ha z
  unfold Perron.N at h
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  push_cast
  exact h

end PairBlock
end CatLib.Frobenius.Tower
