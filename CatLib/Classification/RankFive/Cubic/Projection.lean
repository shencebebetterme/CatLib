/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:58:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Case
public import CatLib.Classification.RankFive.Cubic.Cutoff
public import CatLib.NumberTheory.CubicJointEstimate
public import CatLib.FusionCategory.Indicators.PerronWeight

/-! # The Fourier upper bound for the indicator trace -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

open CongruenceProjection FusionCenter
namespace Case

variable (P : Case C)

theorem reciprocal_vector : P.F.vector (perronReciprocal C) = (P.F.vector D)⁻¹ := by
  funext i
  apply Complex.ofReal_injective
  rw [P.F.ofReal (perronReciprocal C).property,Pi.inv_apply,Complex.ofReal_inv,
    P.F.ofReal globalFPDim_mem_dimensionField,perronReciprocal_val,map_inv₀]

variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "X" => perronReciprocal C
local notation "Y" => indicatorPerron p hs hp
local notation "J" => 2 * P.F.coefficient X + P.F.coefficient Y

theorem upper :
    2 * tr (P.F.vector D)⁻¹ + tr (P.F.vector Y) ≤
      2 * ‖J‖ + 9 * (P.F.vector D 0)⁻¹ + 6 * Real.sqrt (P.F.vector D 0)⁻¹ := by
  have x := P.F.coefficient_re X
  rw [P.reciprocal_vector,perronReciprocal_re] at x
  have y := P.F.coefficient_re Y
  have j := (neg_le_abs (J).re).trans (Complex.abs_re_le_norm (J))
  norm_num [Complex.add_re,Complex.mul_re] at j
  have b := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (indicatorPerron_sharp_norm_le p hs hp P.rank))
  rw [perronReciprocal_re] at b
  rw [Frame.vector_zero,Complex.ofReal_re]
  linarith

/-- The joint estimate and the trace congruences force the integral spectrum. -/
theorem projected {N : ℕ} [NeZero N] (π : (ZMod N)ˣ →* Γ)
    (onto : Function.Surjective π)
    (act : ∀ (u : (ZMod N)ˣ) (τ : G),
      τ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (1 : ZMod N) ^ (u : ZMod N).val →
      ∀ x : K, (π u x : ℂ) = τ x)
    (joint : let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (P.F.character.comp π)
             ∀ l m : ℂ, Real.sqrt χ.conductor *
               ‖l * P.F.coefficient X + m * P.F.coefficient Y‖ ≤
               jointNumerator χ.conductor (χ.primitiveCharacter 2) l m)
    (q : Indicator P.r P.t (tr (P.F.vector Y)))
    {w : Triple} (m : P.F.order.Minimal w) :
    P.r = 7 ∧ P.t = 7 ∧ tr (P.F.vector D) = 42 ∧ CyclicCubic.norm (P.F.vector D) = 343 ∧
      spread w = 7 := by
  obtain ⟨a,b,c⟩ := P.F.projected π onto act X Y joint m
  rw [P.reciprocal_vector] at a c
  exact P.spectrum q.three m ((P.orbit q.three).estimates q (P.upper p hs hp) a b c)

end Case

end CatLib.RankFive.Cubic
