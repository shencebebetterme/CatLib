/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:47:16 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricForm
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # An anisotropic metric plane over every prime field -/

@[expose] public section
noncomputable section
namespace CatLib.MetricNormPlane
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (p : ℕ) [hp : Fact p.Prime]
local notation "K" => GaloisField p 2
local notation "G" => Multiplicative (GaloisField p 2)
local notation "N" => Algebra.norm (ZMod p) (S := GaloisField p 2)
local notation "ψ" => (ZMod.stdAddChar («N» := p))

theorem norm_formula (x : K) :
    algebraMap (ZMod p) (K) (N x) = x^p * x := by
  rw [FiniteField.algebraMap_norm_eq_pow,GaloisField.card _ _ (by decide),
    Nat.card_eq_fintype_card,ZMod.card]
  have t : p^2-1 = (p+1)*(p-1) := by
    have a := hp.out.one_lt
    rw [Nat.mul_sub,Nat.mul_one,add_mul,one_mul,sq]
    omega
  rw [t,Nat.mul_div_cancel _ (by have := hp.out.one_lt; omega),pow_succ]

theorem polarization_add (x y z : K) :
    N (x+y+z) - (N (x+y) + N z) =
      (N (x+z) - (N x + N z)) + (N (y+z) - (N y + N z)) := by
  apply (algebraMap (ZMod p) (K)).injective
  simp only [map_add,map_sub,norm_formula,add_pow_char]
  ring

def form : PreMetricForm ℂ (G) where
  q x := ((ψ).val_isUnit (N x.toAdd)).unit
  inv x := by
    have e : N (-x.toAdd) = N x.toAdd := by
      have t : N (-1) = 1 := by
        have h := Algebra.norm_algebraMap (S:=K) (-1 : ZMod p)
        rw [map_neg,map_one,GaloisField.finrank _ (by decide),neg_one_sq] at h
        exact h
      rw [← neg_one_mul x.toAdd,map_mul,t,one_mul]
    change ((ψ).val_isUnit (N (-x.toAdd))).unit = _
    rw [e]
  polar_mul x y z := by
    apply Units.ext
    simp only [polarization,Units.val_div_eq_div_val,Units.val_mul,IsUnit.unit_spec,
      toAdd_mul,← AddChar.map_add_eq_mul,← AddChar.map_sub_eq_div,
      polarization_add]

theorem anisotropic (x : G) : (form p).q x = 1 ↔ x = 1 := by
  change ((ψ).val_isUnit (N x.toAdd)).unit = 1 ↔ _
  rw [← Units.val_inj,IsUnit.unit_spec,Units.val_one,← (ψ).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff,Algebra.norm_eq_zero_iff]
  rfl

theorem gauss [Fintype (GaloisField p 2)] : ∑ x : K, ψ (N x) = -(p : ℂ) := by
  have eq (c : ZMod p) (hc : c ≠ 0) : ∑ x : K, ψ (c*N x) = ∑ x : K, ψ (N x) := by
    obtain ⟨a,rfl⟩ := FiniteField.norm_surjective (ZMod p) (K) c
    let e := Equiv.mulLeft₀ a (Algebra.norm_ne_zero_iff.mp hc)
    simpa only [e,Equiv.mulLeft₀_apply,map_mul] using Equiv.sum_comp e (fun x => ψ (N x))
  have t : ∑ c : ZMod p, ∑ x : K, ψ (c*N x) = (p:ℂ) := by
    rw [sum_comm]
    simp only [fun x : K => AddChar.sum_mulShift (N x) (ZMod.isPrimitive_stdAddChar p),
      Algebra.norm_eq_zero_iff,ZMod.card]
    simp
  have card : Fintype.card (K) = p^2 := by rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)),
    sum_congr rfl (fun c h => eq c (mem_erase.mp h).1),sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at t
  have a : 1 < p := hp.out.one_lt
  simp only [zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,card,nsmul_eq_mul,
    mul_one,Nat.cast_sub a.le,Nat.cast_one,Nat.cast_pow] at t
  apply mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast a.ne' : (p:ℂ) ≠ 1))
  linear_combination t

theorem sum_form [Fintype (Multiplicative (GaloisField p 2))] :
    ∑ x : G, ((form p).q x : ℂ) = -(p:ℂ) := by
  let := Fintype.ofFinite (K)
  rw [← gauss p,← Equiv.sum_comp (Multiplicative.ofAdd : K ≃ G)]
  rfl

/-- Translation by a radical element would multiply the nonzero Gauss
sum by the value of the form on that element. -/
theorem metric : (form p).IsMetric := by
  intro x h
  let := Fintype.ofFinite (G)
  let f (y : G) := ((form p).q y : ℂ)
  have t (y : G) : f (x*y) = f x * f y := by
    exact congrArg Units.val (div_eq_one.mp (h y))
  have eq : ∑ y, f (x*y) = ∑ y, f y := Equiv.sum_comp (Equiv.mulLeft x) f
  simp_rw [t] at eq
  rw [← mul_sum] at eq
  have nz : ∑ y, f y ≠ 0 := by
    rw [show ∑ y, f y = -(p:ℂ) from sum_form p]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact (anisotropic p x).mp (Units.ext (mul_right_cancel₀ nz (eq.trans (one_mul _).symm)))

end CatLib.MetricNormPlane
