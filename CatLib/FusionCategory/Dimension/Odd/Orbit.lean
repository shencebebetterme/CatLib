/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:51:11 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Rows

/-! # The Galois orbit of a restricted Hopf row -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

open FusionCenter.Restriction ModularDimension
open scoped ComplexConjugate
attribute [local instance] BraidedFusionCategory.ofExisting
namespace Data
variable (D : Data C) [Fintype (SimpleClass (Center C))]
local notation "R" => ribbonCenterOfSpherical ℂ D.p D.hs
local notation "S" => centerNormalizedS D.p (R)
local notation "H" => centerBraidingTwist_induced D.p

theorem entry (b : L) : S (v) b = (D.center.d b : ℂ) / (D.mass : ℂ) := by
  rw [vacuum_entry]; dsimp only; rw [D.center_dim,D.global]
  rfl

theorem row_galois (b : L) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ c : L, D.center.d c = D.center.d b ∧ vacuum c = vacuum b ∧
      ∀ i : I, σ (D.row b i) = D.row c i := by
  obtain ⟨π,ε,sign,w,_⟩ := centerHopf_galois_permutation D.p D.hs (R) (H) σ.toRingEquiv
  have mass : (D.mass : ℂ) ≠ 0 := D.global ▸ sphericalGlobalDimension_ne_zero D.p D.hs
  have e : (D.center.d b : ℂ) = ε b * D.center.d (π b) := by
    have t := w b (v)
    rw [D.entry,D.entry,map_div₀,map_natCast,map_natCast,← mul_div_assoc] at t
    exact (div_left_inj' mass).mp t
  have s : ε b = 1 := by
    rcases sign b with l|l
    · exact l
    rw [l,neg_one_mul,← add_eq_zero_iff_eq_neg] at e
    obtain ⟨k,h⟩ := D.center.odd_simple b
    have : D.center.d b + D.center.d (π b) = 0 := by exact_mod_cast e
    omega
  rw [s,one_mul] at e
  have m (i : I) : σ (D.row b i) = D.row (π b) i := by
    rw [row,row,map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_natCast]
    exact congrArg (· * (coeff j i : ℂ)) ((w b j).trans (by rw [s,one_mul]))
  refine ⟨π b,by exact_mod_cast e.symm,?_,m⟩
  have r := m (u)
  rw [D.row_unit,D.row_unit,map_natCast] at r
  exact_mod_cast r.symm

theorem row_integral (b : L) {f : ℕ} (h : D.mass = D.center.d b * f) (i : I) :
    IsIntegral ℤ ((f : ℂ) * D.row b i) := by
  have nz : (D.mass : ℂ) ≠ 0 := D.global ▸ sphericalGlobalDimension_ne_zero D.p D.hs
  have e : (D.mass : ℂ) = D.center.d b * (f : ℂ) := by exact_mod_cast h
  have one : (f : ℂ) * S (v) b = 1 := by rw [D.entry,← mul_div_assoc,mul_comm,← e,div_self nz]
  rw [row,mul_sum]
  apply IsIntegral.sum
  intro j _
  have q : (f : ℂ) * S j b = hopfLinkCharacter (R) b (GrothendieckRing.of j.rep) := by
    have l : S j b = S (v) b * hopfLinkCharacter (R) b (GrothendieckRing.of j.rep) := by
      rw [vacuum_entry,hopfLinkCharacter_simple]; dsimp only; simp only [ribbonTrace_id_eq_ribbonSimpleDimension]
      change (R).sMatrix ℂ j b / _ = _ * (_ / ribbonSimpleDimension (R) b)
      rw [sMatrix_swap]
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (ribbonSimpleDimension_ne_zero (R) b)]
    rw [l,← mul_assoc,one,one_mul]
  rw [← mul_assoc,q]
  exact (grothendieck_character_isIntegral _ _).mul (isIntegral_natCast _)

theorem row_norm (b : L) {f : ℕ} (h : D.mass = D.center.d b * f) :
    ∑ i : I, D.row b i * conj (D.row b i) = vacuum b * (f : ℂ) := by
  simp_rw [← D.row_dual]
  rw [D.row_product,ite_eq_left rfl,D.entry,h,Nat.cast_mul]
  have nz : (D.center.d b : ℂ) ≠ 0 := by
    obtain ⟨j,q⟩ := D.center.odd_simple b
    exact_mod_cast (show D.center.d b ≠ 0 by omega)
  rw [div_div_eq_mul_div, ← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ nz]

end Data
end CatLib.OddDimension
