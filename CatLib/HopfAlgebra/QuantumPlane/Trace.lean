/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:09:34 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Antipode
public import CatLib.HopfAlgebra.QuantumPlane.Center
public import CatLib.HopfAlgebra.Indicators.AdjointRotation
public import CatLib.TensorCategory.Center.Finite

/-! # The degree-one adjoint indicator of H(ω,m) -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {n : ℕ} [NeZero n]
variable (d : Data k n)
local notation "Z" => ZMod n
local notation "M" => (d.m.val : ZMod n)
local notation "χ" => d.phase
local notation "A" => Plane d
local notation "x" => gen d Letter.X
local notation "y" => gen d Letter.Y
local notation "g" => gen d Letter.G

open HopfIndicator.Adjoint
local notation "C" => Subalgebra.center k (Plane d)
local notation "P" => centerAntipode k (Plane d)
set_option maxHeartbeats 700000

theorem phase_sum (a : ZMod n) : ∑ i : ZMod n, χ (a*i) = if a = 0 then (n : k) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · let z := ∑ i : ZMod n, χ (a*i)
    have e : z = z * χ a := by
      unfold z
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun i => by
        simp [← phase_add,mul_sub,sub_add_cancel]
    exact (mul_eq_zero.mp (show z * (1-χ a) = 0 by rw [mul_sub,mul_one,← e,sub_self])).resolve_right
      (sub_ne_zero.mpr (Ne.symm (mt (phase_eq_one d).mp h)))

theorem winding (v : C) (a : ZMod n) (h : ((P)^2) v = χ a • v) (r : ℤ) :
    ((P)^((2 : ℤ)*r)) v = χ (r*a) • v := by
  rw [zpow_mul,zpow_ofNat]
  induction r using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [zpow_add,zpow_one,LinearEquiv.mul_apply,h,map_smul,ih,smul_smul,
      ← phase_add,Int.cast_add,Int.cast_one,add_mul,one_mul,add_comm a]
  | pred t ih =>
    apply ((P)^2).injective
    rw [← LinearEquiv.mul_apply]
    nth_rw 1 [← zpow_one ((P)^2)]
    rw [← zpow_add,
      show (1 : ℤ) + (-↑t-1) = -↑t by ring,ih,map_smul,h,smul_smul,
      ← phase_add,Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_add_cancel]

theorem fixed_top (h : M = 1) (i : TopIndex n) :
    ((P)^2) (centerOne d h i) = centerOne d h i := by
  apply Subtype.ext
  rw [centerAntipode_pow,centerOne_apply,normal,square_mon]
  cases i <;> simp [topIndex,h]

theorem spectrum (h : M ≠ 1) (i : ZMod n) :
    ((P)^2) (centerOther d h i) = χ ((M-1)*i) • centerOther d h i := by
  apply Subtype.ext
  rw [centerAntipode_pow,centerOther_apply,square_mon]
  change _ = χ ((M-1)*i) • (centerOther d h i).val
  rw [centerOther_apply,← mul_assoc,mul_assoc M M,Units.mul_inv, mul_one,
    sub_mul,one_mul,sub_eq_add_neg,add_comm]

omit [NeZero n] in
private theorem diagonal {I : Type} [Fintype I] (b : Module.Basis I k C) (c : I → k)
    (f : C ≃ₗ[k] C) (e : ∀ i, f (b i) = c i • b i) :
    LinearMap.trace k _ f.toLinearMap = ∑ i, c i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diag,LinearMap.toMatrix_apply,e]

theorem traceOne (h : M = 1) (r : ℤ) :
    LinearMap.trace k _ ((P)^((-2 : ℤ)*r)).toLinearMap = ((2*n-1 : ℕ) : k) := by
  rw [diagonal d (centerOne d h) (fun _ => 1),← finrank_centerOne d h,
    Module.finrank_eq_card_basis (centerOne d h)]
  · simp
  · intro i
    rw [neg_mul,← mul_neg]
    simpa using winding d (centerOne d h i) 0 (by simpa using fixed_top d h i) (-r)

theorem traceOther (h : M ≠ 1) (r : ℤ) :
    LinearMap.trace k _ ((P)^((-2 : ℤ)*r)).toLinearMap =
      if (n : ℤ) ∣ r * (((M).val : ℤ)-1) then (n : k) else 0 := by
  rw [diagonal d (centerOther d h) (fun i => χ ((-r : ℤ)*(M-1)*i))]
  · rw [phase_sum]
    congr 1
    exact propext (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [neg_mul])
  · intro i
    rw [neg_mul,← mul_neg,mul_assoc]
    exact winding d _ _ (spectrum d h i) (-r)

open CategoryTheory MonoidalCategory FusionCenter FusionCenter.PivotalPair HigherIndicator
open FiniteModuleRep HopfAlgebra

local instance : RigidCategory (FiniteModuleRep k (Plane d)) :=
  FiniteModuleRep.rigidCategory (finite_antipode_bijective k (Plane d))

variable {I : FiniteModuleRep k (Plane d) ⥤ Center (FiniteModuleRep k (Plane d))}
  (a : Center.forget _ ⊣ I)

/-- Theorem 7.6(a), with the count corrected using (7.5). -/
theorem indicatorOne (h : M = 1) (r : ℤ) :
    positive k (adjoint a) 0 r = ((2*n-1 : ℕ) : k) := by
  rw [trace_center,traceOne d h]

/-- Theorem 7.6(b). -/
theorem indicatorOther (h : M ≠ 1) (r : ℤ) :
    positive k (adjoint a) 0 r =
      if (n : ℤ) ∣ r * (((M).val : ℤ)-1) then (n : k) else 0 := by
  rw [trace_center,traceOther d h]

variable (k) [CharZero k]

def two : Data k 2 where
  ω := -1
  root := IsPrimitiveRoot.neg_one 0 (by decide)
  m := 1

/-- At N = 2, ω = −1 and m = 1 the indicator is three for every winding.
This example works over every characteristic-zero field, in particular over ℂ. -/
theorem printed_failure :
    ∃ (J : FiniteModuleRep k (Plane (two k)) ⥤ Center (FiniteModuleRep k (Plane (two k))))
      (b : Center.forget _ ⊣ J), ∀ r : ℤ, positive k (adjoint b) 0 r = 3 ∧
        positive k (adjoint b) 0 r ≠ (2 : k) * (2-1) := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k (Plane (two k)))
  obtain ⟨J,b⟩ := CentralEnd.finiteAdjunction k (FiniteModuleRep k (Plane (two k)))
  refine ⟨J,b,fun r => ?_⟩
  rw [indicatorOne (two k) b (by rfl)]
  norm_num

end CatLib.QuantumPlane
