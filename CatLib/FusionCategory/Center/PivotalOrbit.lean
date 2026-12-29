/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:06:52 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.DimensionFieldLift
public import CatLib.FusionCategory.Indicators.PerronWeight
public import CatLib.FusionCategory.Center.CharacterLabel
public import CatLib.FusionCategory.Center.DualCodegreeColumns
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.NumberTheory.CyclotomicPullback
public import CatLib.Modular.GaloisSecond

/-! # The pivotal Galois orbit inside the induced unit

For any spherical pivot its simple dimensions generate the intrinsic
dimension field. The character labels on this orbit are exactly the
Galois translates of the vacuum row in the normalized modular matrix,
as in Palcoux, *Grothendieck rings of rank 5*, §§3.1 and 5.1.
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

include hs in
theorem spherical_mem_dimensionField (X : C) : pivotalDimension ℂ p X ∈ K := by
  rw [pivotalDimension_sum_simples ℂ p X]
  exact (K).sum_mem fun i _ => (K).mul_mem ((K).natCast_mem _) (pivotal_mem_dimensionField p hs i)

include hs in
theorem spherical_global_mem_dimensionField : D ∈ K :=
  (K).sum_mem fun i _ => (K).pow_mem (pivotal_mem_dimensionField p hs i) 2

/-- The conjugate pivotal characters are indexed without repetitions by
automorphisms of the intrinsic dimension field. -/
def pivotalOrbit : G ↪ (GrothendieckRing C →+* ℂ) where
  toFun g := (σ g).toRingHom.comp (pivotalCharacter p)
  inj' := by
    intro a b h
    apply dimensionFieldLift_distinct C
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨i, rfl⟩
    have val := DFunLike.congr_fun h (GrothendieckRing.of i.rep)
    change σ a (simpleDimension C i) = σ b (simpleDimension C i)
    change σ a (pivotalCharacter p (GrothendieckRing.of i.rep)) =
      σ b (pivotalCharacter p (GrothendieckRing.of i.rep)) at val
    rw [pivotalCharacter_of] at val
    rcases pivotal_eq_signed p hs i with eq | eq
    · rwa [eq] at val
    · simpa only [eq, map_neg, neg_inj] using val

theorem pivotalOrbit_apply (g : G) (X : C) :
    pivotalOrbit p hs g (GrothendieckRing.of X) = σ g (pivotalDimension ℂ p X) := by
  change σ g (pivotalCharacter p (GrothendieckRing.of X)) = _
  rw [pivotalCharacter_of]

theorem pivotalOrbit_codegree (g : G) :
    dualCodegree (pivotalOrbit p hs g) = σ g D :=
  dualCodegree_conjugate_pivotal p hs (σ g).toRingEquiv

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "unit" => (fusionUnitClass (C := Center C) ℂ)

/-- The actual induced labels of the pivotal Galois orbit. -/
def pivotalLabels : G ↪ L := (pivotalOrbit p hs).trans (characterLabel p hs)

local notation "X" => pivotalLabels p hs

theorem pivotalLabels_twist (g : G) : (T (X g))⁻¹ = 1 := by
  rw [show T (X g) = 1 from (characterLabel_spec p hs (pivotalOrbit p hs g)).1, inv_one]

theorem pivotalLabels_vacuum (g : G) : Restriction.vacuum (X g) = 1 :=
  (characterLabel_spec p hs (pivotalOrbit p hs g)).2.1

theorem pivotalLabels_row (g : G) (b : L) : S (X g) b = σ g (S unit b) := by
  have eq := (characterLabel_spec p hs (pivotalOrbit p hs g)).2.2 b
  rw [pivotalOrbit_apply, pivotalOrbit_codegree, ← map_div₀] at eq
  have vac : S unit b = pivotalDimension ℂ p b.rep.1 / D := by
    simp only [Restriction.vacuum_entry, centerDimension_eq_pivotalDimension p (r)
      (centerBraidingTwist_induced p)]
  rw [vac]
  exact eq

omit [Fintype (SimpleClass (Center C))] in
theorem spherical_vacuum_mem_dimensionField (b : L) : S unit b ∈ K := by
  simp only [Restriction.vacuum_entry, centerDimension_eq_pivotalDimension p (r)
    (centerBraidingTwist_induced p)]
  exact (K).div_mem (spherical_mem_dimensionField p hs _) (spherical_global_mem_dimensionField p hs)

variable {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N:=N)
      (fun i => (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i)⁻¹)
      (centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs)))
local notation "ζ" => ZMod.stdAddChar (1:ZMod N)
local notation "s" => inversion (ZMod N)

omit [NeZero N] in
include M in
theorem pivotalLabels_one : X 1 = unit := by
  have vec : basisVector (X 1) = basisVector unit := by
    apply (M.action s).injective
    ext b
    rw [M.inversion_coord, M.inversion_coord, pivotalLabels_row,
      dimensionFieldLift_one C (spherical_vacuum_mem_dimensionField p hs b)]
  by_contra ne
  have h := congrArg (fun v : EuclideanSpace ℂ L => v unit) vec
  simp [basisVector] at h
  exact ne h.symm

include M in
/-- At the actual center level the cyclotomic action restricts to a
surjective quotient of the unit group onto the intrinsic Galois group. -/
theorem exists_pivotal_quotient :
    ∃ π : (ZMod N)ˣ →* G, Function.Surjective π ∧ π (-1) = 1 ∧
      ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ), τ ζ = ζ^(u:ZMod N).val →
        ∀ x : K, (π u x : ℂ) = τ x := by
  have per : ∀ i, T i ^ N = 1 := by
    intro i
    have h := M.upper_pow_level i
    rwa [inv_pow, inv_eq_one] at h
  let := dimensionField_finite C
  let := dimensionField_isAbelianGalois C
  let root := stdAddChar_one_primitive N
  have inc : K ≤ ℚ⟮ζ⟯ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have mem := (indicatorValueField_eq_adjoin_root root).le
      (pivotalDimension_mem_twistLevelField p hs (r) (centerBraidingTwist_induced p) per i.rep)
    rcases pivotal_eq_signed p hs i with h | h
    · rwa [h] at mem
    · rw [h] at mem
      have h' := (ℚ⟮ζ⟯).neg_mem mem
      rwa [neg_neg] at h'
  exact cyclotomic_restriction_to_real_field root K inc (fun x => dimensionField_conjugates_real C x 1)

variable (π : (ZMod N)ˣ →* (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ x : dimensionField C, (π u x : ℂ) = τ x)

include hπ in
/-- The inverse diagonal acts on the pivotal labels by left translation. -/
theorem pivotalLabels_move (u : (ZMod N)ˣ) (g : G) :
    M.action (diagonal u⁻¹) (basisVector (X g)) = basisVector (X (π u * g)) := by
  obtain ⟨γ, power, diag⟩ := centerCyclotomicDiagonals p hs (r) (centerBraidingTwist_induced p) M
  apply (M.action s).injective
  ext b
  rw [diag, M.inversion_coord, pivotalLabels_row, pivotalLabels_row]
  let z : K := ⟨S unit b, spherical_vacuum_mem_dimensionField p hs b⟩
  change γ u (σ g z) = σ (π u * g) z
  rw [dimensionFieldLift_apply, dimensionFieldLift_apply]
  exact (hπ u (γ u).toRatAlgEquiv (power u) (g z)).symm

end CatLib.IntrinsicSphericalization
