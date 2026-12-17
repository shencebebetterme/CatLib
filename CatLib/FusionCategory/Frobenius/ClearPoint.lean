/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:27:09 +08:00
-/
module

public import Mathlib.RingTheory.Localization.BaseChange

/-! # Clearing two equations on one localized point

One equation is homogeneous, while the other is normalized at a
specified vector. Clearing denominators preserves the first exactly
and scales the second by an element of the multiplicative set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open scoped TensorProduct

variable {R A B D : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module R A] [Module R B] [Module R D] (S : Submonoid R)
local notation "L" => Localization S

theorem clear_point (f g : A →ₗ[R] B) (m : A →ₗ[R] D) (d : D) (x : L ⊗[R] A)
    (hc : f.baseChange L x = g.baseChange L x)
    (hm : m.baseChange L x = (1 : L) ⊗ₜ[R] d) :
    ∃ (t : S) (y : A), f y = g y ∧ m y = t.val • d := by
  obtain ⟨z,rfl⟩ := (LocalizedModule.equivTensorProduct S A).surjective x
  induction z using LocalizedModule.induction_on with
  | h a s =>
    have e : LocalizedModule.mk (f a) s = LocalizedModule.mk (g a) s := by
      apply (LocalizedModule.equivTensorProduct S B).injective
      simpa only [LocalizedModule.equivTensorProduct_apply_mk, LinearMap.baseChange_tmul] using hc
    have h : LocalizedModule.mk (m a) s = LocalizedModule.mk d (1 : S) := by
      apply (LocalizedModule.equivTensorProduct S D).injective
      simpa only [LocalizedModule.equivTensorProduct_apply_mk, LinearMap.baseChange_tmul,
        Localization.mk_one_eq_algebraMap, map_one] using hm
    obtain ⟨u,hu⟩ := LocalizedModule.mk_eq.mp e
    obtain ⟨v,hv⟩ := LocalizedModule.mk_eq.mp h
    rw [one_smul] at hv
    refine ⟨v * (u*s) * s, (v * (u*s)).val • a, ?_, ?_⟩
    · simp only [map_smul, Submonoid.coe_mul, mul_smul]
      exact congrArg (v.val • ·) hu
    · rw [map_smul, mul_comm v (u*s)]
      change ((u*s).val * v.val) • m a = ((u*s).val * v.val * s.val) • d
      rw [mul_smul, mul_smul, mul_smul]
      exact congrArg ((u*s).val • ·) hv

end CatLib.Frobenius
