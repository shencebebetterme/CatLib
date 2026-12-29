/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:23:20 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PerronFourier
public import CatLib.FusionCategory.Sphericalization.CodegreeField
public import CatLib.NumberTheory.QuadraticCharacterOrbit

/-! # The joint estimates in a quadratic dimension field

The same conductor controls the two distinguished Fourier differences
and the simultaneous Bessel bound on any family of columns.
This gives the estimates of Palcoux, *Grothendieck rings of rank 5*,
§10, (10.2), and §12.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory IntermediateField FusionCenter InducedUnit
  CharacterProjector CongruenceProjection
open scoped Classical MatrixGroups IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "I" => SimpleClass C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "D" => (∑ a : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep a) ^ 2)
local notation "σ" => dimensionFieldLift C
variable (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

open QuadraticCharacter
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "L" => SimpleClass (Center C)
variable (deg : Module.finrank ℚ (dimensionField C) = 2)
    (τ : dimensionField C ≃ₐ[ℚ] dimensionField C) (ne : τ ≠ 1)

local notation "x" => perronReciprocal C
local notation "y" => indicatorPerron p hs hp
local notation "Δ" => (Complex.re (τ x:ℂ) - Complex.re (x:ℂ))
local notation "Γ" => (Complex.re (τ y:ℂ) - Complex.re (y:ℂ))

section
variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
variable {N : ℕ} [NeZero N]
variable (π : (ZMod N)ˣ →* (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ z : dimensionField C, (π u z : ℂ) = τ z)

local notation "card" => Eq.trans (dimensionField_card C) deg

include hπ ne in
theorem perron_quadratic_at (surj : Function.Surjective π) (neg : π (-1) = 1) :
    let c := (pull card π).conductor
    (c = 5 ∨ 8 ≤ c) ∧ Δ^2 ≤ 1 / c ∧
      (Odd c → |Γ| ≤ 1 / Real.sqrt c) ∧
      (Even c → 2*|Δ| + |Γ| ≤ 2 / Real.sqrt c) ∧
      (c = 5 → |4*Δ + Γ| ≤ 3 / Real.sqrt 5) := by
  have joint (l m : ℂ) :
      let χ := pull card π
      Real.sqrt χ.conductor *
        ‖l * ((x:ℂ) - (τ x:ℂ)) + m * ((y:ℂ) - (τ y:ℂ))‖ ≤
          jointNumerator χ.conductor (χ.primitiveCharacter 2) l m := by
    simpa only [pull, difference card ne, AlgEquiv.one_apply] using perron_joint_bound p hs hp π hπ (sign card) l m
  have h := joint_quadratic (pull card π) joint (pull_even card π neg)
    (pull_sq card π) (pull_moves card π surj ne)
  have eqx : ((x:ℂ) - (τ x:ℂ)).re = -Δ := by rw [Complex.sub_re, neg_sub]
  have eqy : ((y:ℂ) - (τ y:ℂ)).re = -Γ := by rw [Complex.sub_re, neg_sub]
  simpa only [eqx, eqy, neg_sq, abs_neg, mul_neg, ← neg_add] using h

include hπ ne hs in
theorem pivotal_quadratic_columns {O : Type*} [Fintype O] (Y : O ↪ R) :
    let c := (pull card π).conductor
    ∑ j, ‖σ τ ((dualCodegree (Y j))⁻¹) - (dualCodegree (Y j))⁻¹‖^2 ≤ 2 / (c:ℝ) := by
  have h := pivotal_codegree_bound p hs π hπ (sign card) Y
  have at_one (j : O) : σ 1 ((dualCodegree (Y j))⁻¹) = (dualCodegree (Y j))⁻¹ :=
    dimensionFieldLift_one C ((K).inv_mem (ordinaryCodegree_conjugate_mem_dimensionField (Y j) 1))
  simp only [difference card ne, at_one] at h
  have degree : (Module.finrank ℚ (dimensionField C):ℝ) = 2 := by exact_mod_cast deg
  rw [degree] at h
  dsimp only [pull]
  simp_rw [norm_sub_rev (σ τ _)]
  exact h

end

include deg ne in
/-- The four joint inequalities with one common conductor. -/
theorem perron_quadratic :
    ∃ c : ℕ, (c = 5 ∨ 8 ≤ c) ∧ Δ^2 ≤ 1 / c ∧
      (Odd c → |Γ| ≤ 1 / Real.sqrt c) ∧
      (Even c → 2*|Δ| + |Γ| ≤ 2 / Real.sqrt c) ∧
      (c = 5 → |4*Δ + Γ| ≤ 3 / Real.sqrt 5) := by
  let := dimensionField_finite C
  let := Fintype.ofFinite G
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p hs (r) (centerBraidingTwist_induced p)
  obtain ⟨φ, surj, neg, hφ⟩ := exists_pivotal_quotient p hs M
  exact ⟨_, perron_quadratic_at p hs hp deg τ ne φ hφ surj neg⟩

include deg ne in
/-- The common conductor also controls all codegree columns simultaneously.
Its square multiple relation allows a specified squarefree radicand. -/
theorem perron_quadratic_codegrees {m : ℕ} (sf : Squarefree m)
    (β : (Real.sqrt m : ℂ) ∈ K) (flip : σ τ (Real.sqrt m : ℂ) = -(Real.sqrt m : ℂ)) :
    ∃ c : ℕ, (∃ k : ℤ, (c:ℤ) = fundamentalDiscriminant m * k^2) ∧
      ((c = 5 ∨ 8 ≤ c) ∧ Δ^2 ≤ 1 / c ∧
      (Odd c → |Γ| ≤ 1 / Real.sqrt c) ∧
      (Even c → 2*|Δ| + |Γ| ≤ 2 / Real.sqrt c) ∧
      (c = 5 → |4*Δ + Γ| ≤ 3 / Real.sqrt 5)) ∧
      ∀ {O : Type*} [Fintype O] (Y : O ↪ R),
        ∑ j, ‖σ τ ((dualCodegree (Y j))⁻¹) - (dualCodegree (Y j))⁻¹‖^2 ≤ 2 / (c:ℝ) := by
  let := dimensionField_finite C
  let := Fintype.ofFinite G
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p hs (r) (centerBraidingTwist_induced p)
  obtain ⟨φ, surj, neg, hφ⟩ := exists_pivotal_quotient p hs M
  have hflip : (τ ⟨(Real.sqrt m : ℂ), β⟩ : ℂ) = -(Real.sqrt m : ℂ) :=
    (dimensionFieldLift_apply C τ ⟨_, β⟩).symm.trans flip
  exact ⟨_, pull_discriminant ((dimensionField_card C).trans deg) φ neg hφ ne sf β hflip,
    perron_quadratic_at p hs hp deg τ ne φ hφ surj neg,
    fun Y => pivotal_quadratic_columns p hs deg τ ne φ hφ Y⟩

end CatLib.IntrinsicSphericalization
