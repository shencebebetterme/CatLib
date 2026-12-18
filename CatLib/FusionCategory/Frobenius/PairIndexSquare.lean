/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:27:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairSecondExchange

/-! # The complementary index of an unequal weakly integral pair is a square -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C

open IntrinsicSphericalization
namespace Perron

private theorem rational_scale {q t : ℝ} (pos : 0 < q) (diff : q ≠ 1)
    (rat : ∃ a : ℚ, q = a) {r s u v : ℤ} (hu : u^2 = 1) (hv : v^2 = 1)
    (rel : q * r + s = t * ((u : ℝ) - q*v)) : ∃ a : ℚ, t = a := by
  have nz : (u : ℝ) - q*v ≠ 0 := by
    intro zero
    have su : (u : ℝ)^2 = 1 := by exact_mod_cast hu
    have sv : (v : ℝ)^2 = 1 := by exact_mod_cast hv
    rw [sub_eq_zero.mp zero,mul_pow,sv,mul_one] at su
    exact diff (by nlinarith)
  obtain ⟨a,rfl⟩ := rat
  refine ⟨(a*r+s) / (u-a*v),?_⟩
  push_cast
  exact (eq_div_iff nz).mpr rel.symm

/-- The index is a square without a restriction on twist orders. -/
theorem index_root {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (diff : f x ≠ f y) (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ d : ℕ, 0 < d ∧ f y / Real.sqrt (pairEigenvalue x y) = d := by
  obtain ⟨p,hs,hp⟩ := positive_spherical_of_pseudoUnitary (pseudoUnitary_of_weaklyIntegral weak)
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have rev : piece C 1 y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C 1 x by rw [pair]; simp),pair,Set.pair_comm]
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  obtain ⟨sy⟩ := odd_pair_selfDual two rev oy (Ne.symm diff)
  obtain ⟨r,t,u,v,hu,hv,h⟩ := pair_second_exchange two odd ne pair sd sy p hs hp
  have posE := eigenvalue_pos two odd ne pair sd
  have rat := rational_scale (div_pos (pos x) (pos y))
    (fun e => diff ((div_eq_one_iff_eq (pos y).ne').mp e))
    (rational_ratio weak (x := x) (y := y) (by rw [pair]; simp)) hu hv h
  apply integral_nat (div_pos (pos y) (Real.sqrt_pos.mpr posE)) rat
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,div_pow,Real.sq_sqrt posE.le]
  exact pair_index_integral two odd ne pair sd weak

theorem index_square {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (diff : f x ≠ f y) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {n : ℕ} (en : f y ^ 2 / pairEigenvalue x y = n) :
    ∃ d : ℕ, 0 < d ∧ n = d^2 := by
  obtain ⟨d,hd,eq⟩ := index_root two odd ne pair diff weak
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  have h := congrArg (· ^ 2) eq
  rw [div_pow,Real.sq_sqrt (eigenvalue_pos two odd ne pair sd).le,en] at h
  exact ⟨d,hd,by exact_mod_cast h⟩

end Perron
end CatLib.Frobenius.Tower
