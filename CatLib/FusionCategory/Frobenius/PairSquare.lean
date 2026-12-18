/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:33:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkDenominator
public import CatLib.FusionCategory.Frobenius.PairLink

/-! # A square divisor from the Hopf link in a two-label component -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
open IntrinsicSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C
local notation "F" => fusionBasedRingData (C := C) ℂ
local notation "T" => BasedRingData.upperCentralSeries (F)

/-- The square divisor controls the ratio of the actual FP dimensions,
regardless of whether the proposed divisibility fails. -/
theorem link_square {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1) (diff : f x ≠ f y)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {n : ℕ} (np : 0 < n) (en : f y ^ 2 / pairEigenvalue x y = n) :
    ∃ d : ℕ, d^2 ∣ n ∧ f x / f y ≤ d := by
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  obtain ⟨r,l,lo,int⟩ := pair_link_witness two odd ne pair sd weak en
  exact link_denominator (div_pos (pos x) (pos y))
    (rational_ratio weak (x := x) (y := y) (by rw [pair]; simp)) np lo int

theorem pair_square_divisor {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1) (diff : f x ≠ f y)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) {X Y : ℕ}
    (hx : f x ^ 2 = X) (hy : f y ^ 2 = Y) :
    ∃ d : ℕ, d^2 ∣ X.gcd Y ∧ X ≤ d^2*Y := by
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  obtain ⟨n,hn,dx,dy,en,_⟩ := eigenvalue_index two odd ne pair sd weak X Y hx hy
  obtain ⟨d,dv,le⟩ := link_square two ne pair odd diff weak hn en
  have bound := pow_le_pow_left₀ (pos x).le ((div_le_iff₀ (pos y)).mp le) 2
  rw [mul_pow,hx,hy] at bound
  exact ⟨d,dv.trans (Nat.dvd_gcd dx dy),by exact_mod_cast bound⟩

/-- A squarefree common divisor of the squared FP dimensions forces the
component to be constant. -/
theorem equal_of_squarefree_gcd {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {X Y : ℕ} (hx : f x ^ 2 = X) (hy : f y ^ 2 = Y) (sf : Squarefree (X.gcd Y)) :
    f x = f y := by
  by_contra diff
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have rev : piece C 1 y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C 1 x by rw [pair]; simp),pair,Set.pair_comm]
  obtain ⟨d,dd,le⟩ := pair_square_divisor two ne pair odd diff weak hx hy
  obtain ⟨e,de,ge⟩ := pair_square_divisor two ne.symm rev oy (Ne.symm diff) weak hy hx
  rw [Nat.gcd_comm] at de
  have one (m : ℕ) (h : m^2 ∣ X.gcd Y) : m = 1 := Nat.isUnit_iff.mp (sf m (by rwa [sq] at h))
  rw [one _ dd,one_pow,one_mul] at le
  rw [one _ de,one_pow,one_mul] at ge
  apply diff
  apply (sq_eq_sq₀ (pos x).le (pos y).le).mp
  rw [hx,hy,le_antisymm le ge]

end Perron
end CatLib.Frobenius.Tower
