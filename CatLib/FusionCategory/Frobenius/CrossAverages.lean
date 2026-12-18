/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:51:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossMass
public import CatLib.FusionCategory.Frobenius.OrbitFactors
public import CatLib.FusionCategory.Frobenius.ScalarActors
public import CatLib.FusionCategory.Frobenius.OrbitExcess

/-! # Commuting the left and right adjoint averages in the signed ring -/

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

theorem signed_reverse (a i j : I) : M (δ i) (δ a) (δ j) = M a i j := by
  have h := signedCoefficient_assoc C a i (δ j) (u)
  have eq (t : I) : (δ t = δ j) = (t = j) :=
    propext (fusionDualClass_involutive (C := C) ℂ).injective.eq_iff
  simp only [signed_pair,eq,mul_ite,mul_one,mul_zero,
    sum_ite_eq',sum_ite_eq,mem_univ,ite_true] at h
  rw [signed_transpose,h]

namespace Cross

def idx (n : ℕ) (i : I) : ℕ := k i n
def dualPiece (n : ℕ) (i : I) : Set I := piece C n (δ i)
def rightIdx (n : ℕ) (i : I) : ℕ := k (δ i) n

local notation "U" n:arg => univ.filter (· ∈ T n)

theorem left_entry (n : ℕ) (i j : I) :
    d i * d j * kernel (piece C n) (idx n) i j =
      ∑ a ∈ U n, ((k (u) n : ℂ) * d a) * (M a i j : ℂ) := by
  rw [kernel,piece_eq_iff]
  split
  · next h =>
    rw [idx,orbit_product h,stage_index i n,mul_sum,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    push_cast
    ring
  next h =>
    rw [mul_zero]
    symm
    apply sum_eq_zero
    intro a ha
    apply mul_eq_zero_of_right
    by_contra nz
    exact h ⟨a,(mem_filter.mp ha).2,(signed_weights C).support _ _ _ nz⟩

theorem right_entry (n : ℕ) (i j : I) :
    d i * d j * kernel (dualPiece n) (rightIdx n) i j =
      ∑ a ∈ U n, ((k (u) n : ℂ) * d a) * (M i (δ a) j : ℂ) := by
  have h := left_entry n (δ i) (δ j)
  rw [simpleDimension_dual,simpleDimension_dual] at h
  refine h.trans (sum_congr rfl fun a _ => ?_)
  have eq := signed_reverse i (δ a) j
  rw [fusionDualClass_involutive (C := C) ℂ a] at eq
  rw [eq]

private theorem compose (s t : Finset I) (f g : I → ℂ) (i j : I) :
    ∑ z, (∑ a ∈ s, f a * (M a i z : ℂ)) * (∑ b ∈ t, g b * (M z (δ b) j : ℂ)) =
    ∑ z, (∑ b ∈ t, g b * (M i (δ b) z : ℂ)) * (∑ a ∈ s, f a * (M a z j : ℂ)) := by
  conv_rhs => enter [2,z]; rw [mul_comm]
  simp only [sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := univ)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm,sum_comm (s := univ)]
  refine sum_congr rfl fun a _ => ?_
  have eq : ∑ z, (M a i z : ℂ) * (M z (δ b) j : ℂ) =
      ∑ z, (M i (δ b) z : ℂ) * (M a z j : ℂ) := by
    exact_mod_cast signedCoefficient_assoc C a i (δ b) j
  calc
    _ = f a * g b * ∑ z, (M a i z : ℂ) * (M z (δ b) j : ℂ) := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ = _ := by rw [eq,mul_sum]; exact sum_congr rfl fun z _ => by ring

theorem commute (n m : ℕ) (i j : I) :
    product d (piece C n) (dualPiece m) (idx n) (rightIdx m) i j =
    product d (dualPiece m) (piece C n) (rightIdx m) (idx n) i j := by
  apply mul_left_cancel₀ (mul_ne_zero ((signed_weights C).nonzero i) ((signed_weights C).nonzero j))
  rw [product,product,mul_sum,mul_sum]
  have eq (z : I) (a b : ℂ) : d i * d j * (a * d z ^ 2 * b) =
      d i * d z * a * (d z * d j * b) := by ring
  simp_rw [eq,left_entry,right_entry]
  exact compose _ _ (fun a => (k (u) n : ℂ) * d a) (fun b => (k (u) m : ℂ) * d b) i j

end Cross
end CatLib.Frobenius.Tower
