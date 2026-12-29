/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:18:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedVacuum
public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.NumberTheory.CongruenceProjection.Quadratic

/-! # Conductor and trace inequalities for the indicator and dimension

These are the joint estimate of Palcoux, *Grothendieck rings of rank 5*,
Lemma 5.2 and the two constant-coefficient inequalities of Lemma 5.3.
The level may be any level giving the specified cyclotomic restriction.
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

local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C:=C) ℂ))
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "X" => pivotalLabels p hs
local notation "L" => SimpleClass (Center C)
local notation "degK" => Module.finrank ℚ (dimensionField C)
local notation "n" => Fintype.card (SimpleClass C)

include hp in
theorem pivotalOrbit_eq (g : G) : pivotalOrbit p hs g = (σ g).toRingHom.comp d := by
  suffices (pivotalOrbit p hs g).toIntLinearMap = ((σ g).toRingHom.comp d).toIntLinearMap from
    RingHom.ext fun x => LinearMap.congr_fun this x
  apply (simpleBasis ℂ).ext
  intro j
  rw [simpleBasis_apply]
  change pivotalOrbit p hs g (GrothendieckRing.of j.rep) = σ g (fusionFPCharacter ℂ
    (GrothendieckRing.of j.rep) : ℂ)
  rw [pivotalOrbit_apply, hp, fusionFPCharacter_of]

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]

/-- Constant coefficient at an arbitrary spherical pivot. -/
theorem pivotal_trace_bounds :
    (∑ g : G, (g (pivotalIndicator p hs) : ℂ).re) ≤ 1 ∧
      2*|(∑ g : G, (g (pivotalReciprocal p hs) : ℂ).re) - (degK:ℝ)/n| +
        2*((degK:ℝ)/n) - 1 ≤ ∑ g : G, (g (pivotalIndicator p hs) : ℂ).re := by
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p hs (r) (centerBraidingTwist_induced p)
  obtain ⟨φ, surj, -, hφ⟩ := exists_pivotal_quotient p hs M
  let : Nonempty I := ⟨fusionUnitClass ℂ⟩
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e := M.orbit_constant X φ (pivotalLabels_twist p hs) (pivotalLabels_move p hs M φ hφ)
    (fun g => (g (pivotalReciprocal p hs) : ℂ)) (fun g => (g (pivotalIndicator p hs) : ℂ))
    (pivotalLabels_first p hs) (pivotalLabels_second p hs M φ hφ surj)
    inducedVacuum hn inducedVacuum_norm (inducedVacuum_pivotal p hs)
    (inducedVacuum_inversion p hs M) (inducedVacuum_upper p hs M)
  simpa only [dimensionField_card C] using e

theorem perron_trace_bounds :
    (∑ g : G, (g (indicatorPerron p hs hp) : ℂ).re) ≤ 1 ∧
      2*|(∑ g : G, (g (perronReciprocal C) : ℂ).re) - (degK:ℝ)/n| +
        2*((degK:ℝ)/n) - 1 ≤ ∑ g : G, (g (indicatorPerron p hs hp) : ℂ).re := by
  rw [← pivotalReciprocal_eq p hs hp, ← pivotalIndicator_eq p hs hp]
  exact pivotal_trace_bounds p hs

/-- Indicator mass left over on any collection of rational-valued rows
outside the dimension orbit. Rationality is needed only for this coefficient. -/
theorem perron_complement_bound {O : Type*} [Fintype O]
    (Y : O ↪ R) (disj : ∀ g j, pivotalOrbit p hs g ≠ Y j)
    (a : O → ℚ) (val : ∀ j,
      (∑ i : I, secondIndicator p i.rep * Y j (GrothendieckRing.of i.rep)) /
        dualCodegree (Y j) = (a j : ℂ)) :
    (∑ g : G, (g (indicatorPerron p hs hp) : ℂ).re)^2 +
      (degK:ℝ) * ∑ j, ‖(a j:ℂ)‖^2 ≤ 1 := by
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p hs (r) (centerBraidingTwist_induced p)
  obtain ⟨φ, surj, -, hφ⟩ := exists_pivotal_quotient p hs M
  let B := Y.trans (characterLabel p hs)
  have sep (g : G) (j : O) : X g ≠ B j :=
    fun h => disj g j ((characterLabel p hs).injective h)
  have cross (g : G) (j : O) : M.second (basisVector (X g)) (B j) = (a j:ℂ) := by
    have tw : (twistScalar ℂ (r) (B j))⁻¹ = 1 := by
      rw [inv_eq_one]
      exact (characterLabel_spec p hs (Y j)).1
    have init : M.second (basisVector (fusionUnitClass ℂ)) (B j) = ((a j : K) : ℂ) := by
      rw [show B j = characterLabel p hs (Y j) from rfl, characterLabel_second, val]
      simp
    rw [pivotalLabels_translate p hs M φ hφ surj g (B j) tw (a j : K) init, map_ratCast]
    simp
  rw [← pivotalIndicator_eq p hs hp, ← dimensionField_card C]
  exact orbitVector_complement X M.second (fun g => (g (pivotalIndicator p hs) : ℂ))
    (pivotalLabels_second p hs M φ hφ surj) B sep (fun j => (a j:ℂ)) cross

variable {N : ℕ} [NeZero N]
variable (π : (ZMod N)ˣ →* (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ x : dimensionField C, (π u x : ℂ) = τ x)

variable (η : (dimensionField C ≃ₐ[ℚ] dimensionField C) →* ℂˣ)

include hπ in
/-- Combined estimate at a spherical pivot. -/
theorem pivotal_joint_bound (l m : ℂ) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    Real.sqrt χ.conductor *
      ‖l * (∑ g : G, (η g:ℂ) * (g (pivotalReciprocal p hs) : ℂ)) +
        m * (∑ g : G, (η g:ℂ) * (g (pivotalIndicator p hs) : ℂ))‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m := by
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p hs (r) (centerBraidingTwist_induced p)
  obtain ⟨φ, surj, -, hφ⟩ := exists_pivotal_quotient p hs M
  obtain ⟨c, a⟩ := cyclotomic_pullback_eq π φ hπ hφ η
  dsimp only
  rw [a, c]
  exact M.orbit_joint X φ (pivotalLabels_twist p hs) (pivotalLabels_move p hs M φ hφ)
    (fun g => (g (pivotalReciprocal p hs) : ℂ)) (fun g => (g (pivotalIndicator p hs) : ℂ))
    (pivotalLabels_first p hs) (pivotalLabels_second p hs M φ hφ surj) η l m

include hπ in
theorem perron_joint_bound (l m : ℂ) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    Real.sqrt χ.conductor *
      ‖l * (∑ g : G, (η g:ℂ) * (g (perronReciprocal C) : ℂ)) +
        m * (∑ g : G, (η g:ℂ) * (g (indicatorPerron p hs hp) : ℂ))‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m := by
  rw [← pivotalReciprocal_eq p hs hp, ← pivotalIndicator_eq p hs hp]
  exact pivotal_joint_bound p hs π hπ η l m

include hs hp hπ in
theorem perron_norm_sq_le :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    ‖∑ g : G, (η g:ℂ) * (g (perronReciprocal C) : ℂ)‖^2 ≤
      1 / (χ.conductor : ℝ) := by
  intro χ
  exact joint_norm_sq χ (perron_joint_bound p hs hp π hπ η)

include hπ hs in
/-- The ordinary multi-column estimate, with no factor from the prime two.
All columns of the chosen family are retained in a single squared norm. -/
theorem pivotal_codegree_bound {O : Type*} [Fintype O] (Y : O ↪ R) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    ∑ j, ‖∑ g : G, (η g:ℂ) * σ g ((dualCodegree (Y j))⁻¹)‖^2 ≤
      (degK:ℝ) / χ.conductor := by
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p hs (r) (centerBraidingTwist_induced p)
  obtain ⟨φ, -, -, hφ⟩ := exists_pivotal_quotient p hs M
  let B := Y.trans (characterLabel p hs)
  have tw (j : O) : ((twistScalar ℂ (r) (B j))⁻¹)^1 = 1 := by
    rw [pow_one, inv_eq_one]
    exact (characterLabel_spec p hs (Y j)).1
  have e := conductor_bound_coordinates M (MulChar.ofUnitHom (η.comp φ)) 1 X B
    (fun i => (η i : ℂ)) (FiniteFourier.character_norm_one η)
    (by simp [pivotalLabels_twist]) tw
    (M.orbit_diagonal X φ (pivotalLabels_move p hs M φ hφ) η)
  have ent (g : G) (j : O) : centerNormalizedS p (r) (X g) (B j) =
      σ g ((dualCodegree (Y j))⁻¹) := pivotalLabels_character_row p hs g (Y j)
  have c := (cyclotomic_pullback_eq π φ hπ hφ η).1
  dsimp only
  rw [c]
  simpa only [ent, dimensionField_card C, one_pow, Nat.gcd_one_right, Nat.cast_one,
    ← mul_div_assoc, mul_one] using e

end CatLib.IntrinsicSphericalization
