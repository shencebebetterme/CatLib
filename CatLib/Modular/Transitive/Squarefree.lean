/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:56:42 +08:00
-/
module

public import CatLib.Modular.Transitive.Spectrum
public import CatLib.Modular.Transitive.Obstruction
public import CatLib.FusionCategory.Center.ProjectiveCongruence
public import Mathlib.Data.Nat.Squarefree

/-! # Squarefreeness of the twist order under transitive Galois action -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "f" => fusionFPDim ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
namespace Action
variable (h : Action r)
include h

/-- Ng–Wang–Zhang, Theorem 5.14, the squarefree assertion.
The first congruence layer would force a large spectrum through
a quadratic sequence of eigenvalues. This proof needs no classification
of representations of the finite modular groups. -/
theorem level_squarefree : Squarefree N := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨k,hk⟩
  let m := p*k
  have hm : N = p*m := by rw [hk,mul_assoc]
  let : Nonempty (SimpleClass C) := ⟨u⟩
  have prime := hp
  have large := (h.large_prime prime ⟨m,hm⟩).1
  obtain ⟨s,small,vals⟩ := h.short_spectrum prime hm
  have zero : (m:ZMod N)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨k,by rw [hm];unfold m;ring⟩
  obtain ⟨ρ,es,et⟩ := exists_ribbon_projective_congruence r h.modular
  have diag : (ribbonTranslationGL r ^ m).val =
      Matrix.diagonal (fun i => (t i)⁻¹ ^ m) := by
    rw [Units.val_pow_eq_pow_val]
    exact Matrix.diagonal_pow _ _
  have per (i : L) : ((t i)⁻¹ ^ m)^p = 1 := by
    rw [← pow_mul,mul_comm,← hm,inv_pow,(ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _),inv_one]
  have eq := TranslationSpectrum.obstruction prime small _ _ m diag
    (fun i => ⟨vals i,per i⟩) zero ρ es et
  have dvd := (projective_translation_pow_eq_one_iff r _).mp eq
  have pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ ribbonTwistLevel_pos r : 0 < p*m)
  rw [hm,mul_comm p] at dvd
  have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_of_mul_dvd_mul_left pos dvd)
  omega

end Action

end CatLib.Transitive
