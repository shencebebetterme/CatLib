/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:59:40 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareLink
public import CatLib.FusionCategory.NearIntegral.Spectrum.FourthTest

/-! # The exact coefficients in the square of the Galois partner -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ


namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
local notation "S" => (r).sMatrix ℂ
local notation "P" => (∑ i : L, weight ρ i)
include W

local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep
local notation "M" => m^2*N
include h

omit [Fintype (SimpleClass (Center C))] in
theorem coefficient_factor (j : L) :
    (N : ℂ) * ((D z)^2-1) * (D j - W.σ (D j)) = G^2 * m * (B j : ℂ) := by
  have e : x*(x-W.σ x) = G := by
    rw [h.pivotal_global]
    linear_combination -W.prod
  have f : G = N*(D z+1) := by
    have w : (κ : ℂ) = m * (N : ℂ) := by exact_mod_cast W.k
    rw [h.pivotal_global,h.pivotal_quadratic,w,W.dim]
    ring
  have w : D j - W.σ (D j) = (B j : ℂ)*(x-W.σ x) := by
    rw [show D j = _ from decomp h p j,map_add,map_mul,map_intCast,map_intCast]
    ring
  rw [w,show (D z)^2-1 = (D z+1)*(m*x) by rw [W.dim]; ring]
  calc
    _ = ((N : ℂ)*(D z+1))*(x*(x-W.σ x))*m*(B j : ℂ) := by ring
    _ = _ := by rw [← f,e,sq]

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => U.tensorPreimage (Center.forget C)
include mem

theorem square_coefficient
    (test : ∀ i, 0 < A i → B i = 0 ∨ m*A i-B i = 0 ∨ B i = m*A i-B i) (j : L) :
    N * ((fusionMultiplicity ℂ z.rep z.rep j.rep : ℤ) - if (u) = j then 1 else 0) =
      if (T).centralizer.mem j then m*P*B j else 0 := by
  have w := W.square_link h mem test j
  apply (Int.cast_injective (α := ℂ))
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
  rw [mul_left_comm, w]
  split_ifs
  · have e := W.coefficient_factor h j
    push_cast at e
    linear_combination (∑ i : L, (weight ρ i : ℂ))*e
  ring

omit mem in
/-- Attaining the lower bound on the cubic coefficient rules out
every interior trace, independent of squarefreeness. -/
theorem extreme_of_mass (mass : N * (F : ℤ) = m^2*P) (i : L) (a : 0 < A i) :
    B i = 0 ∨ m*A i-B i = 0 ∨ B i = m*A i-B i := by
  have eq := (W.trace_eq h i a).2
  have np := h.mass_positive
  rcases (W.endpoints_iff h).mpr ((W.fourth_eq_iff h).mpr mass) i with w|w
  · rw [w,zero_mul] at eq
    have q := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp eq.symm).resolve_left np.ne')
    exact Or.inr (Or.inr (by omega))
  rw [w] at eq
  have q : ((M)+4)*N*(B i*(m*A i-B i)) = 0 := by linear_combination eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (by positivity))).imp_right Or.inl

/-- The equality case can be read off the whole tensor square or just
its coefficient at z. -/
theorem square_coefficient_iff :
    (∀ j : L, N * ((fusionMultiplicity ℂ z.rep z.rep j.rep : ℤ) - if (u) = j then 1 else 0) =
      if (T).centralizer.mem j then m*P*B j else 0) ↔ N * (F : ℤ) = m^2*P := by
  refine ⟨fun w => ?_,fun mass => W.square_coefficient h mem (W.extreme_of_mass h mass)⟩
  have ne : (u) ≠ z := fun e => W.nontrivial (by rw [← e]; exact unit (p:=p))
  have q := w z
  rw [ite_eq_right ne,sub_zero,ite_eq_left (W.generates mem),(W.masses h).2] at q
  linear_combination q

theorem repeated_coefficient (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (test : ∀ i, 0 < A i → B i = 0 ∨ m*A i-B i = 0 ∨ B i = m*A i-B i)
    (i : L) (hi : (T).centralizer.mem i) (b : L) (v : 1 < vacuum b) :
    vacuum b ^ 2 ≤ Int.gcd N (m * B i) := by
  have q := W.square_coefficient h mem test i
  rw [ite_eq_left hi,mul_right_comm m] at q
  exact h.vacuum_sq_le_gcd irr _ ⟨_,q.symm⟩ b v

theorem commutative_of_coefficient (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (sf : Squarefree ((M)+4)) (i : L) (hi : (T).centralizer.mem i)
    (small : Int.gcd N (m * B i) < 4) :
    IsMulCommutative (GrothendieckRing C) := by
  have q := W.square_coefficient h mem (W.extreme h sf) i
  rw [ite_eq_left hi,mul_right_comm m] at q
  exact h.commutative_of_small_gcd irr _ ⟨_,q.symm⟩ small


end Column
end Spectrum
end CatLib.IsNearIntegralAt
