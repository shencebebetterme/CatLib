/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:08:49 +08:00
-/
module

public import CatLib.Classification.RankFive.SignedProfile
public import CatLib.NumberTheory.FixedIntegers

/-! # Signed character values when the joint weights separate rows

The stabilizer of the intrinsic field fixes both masses. Hence it acts
trivially on a separated signed table. In particular all signed entries
are real, and bilinear orthogonality on the undualized basis suffices.
These are useful both for quadratic and for quartic descent.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)
local notation "E" => f (e)

local notation "L" => dimensionField C

/-- A positive real algebraic integer fixed by the full absolute group
is a positive rational integer. -/
theorem nat_of_fixed_real {x : ℝ} (pos : 0 < x) (int : IsIntegral ℤ (x : ℂ))
    (fixed : ∀ σ : G, σ (x : ℂ) = (x : ℂ)) : ∃ n : ℕ, 0 < n ∧ x = n := by
  obtain ⟨z,h⟩ := integer_of_fixed_complex int fixed
  have eq : (z:ℝ) = x := by exact_mod_cast h
  have hp : 0 < (z:ℝ) := eq.symm ▸ pos
  have zp : 0 < z := by exact_mod_cast hp
  refine ⟨z.toNat,by omega,?_⟩
  rw [← eq,← Int.cast_natCast,Int.toNat_of_nonneg zp.le]

omit [Fintype (signedGrothendieckRing C →+* ℂ)] in
theorem signed_ratio_integral (χ : K) : IsIntegral ℤ ((E) / f χ) := by
  have h := signedInduction_dimension C (χ.comp q)
  rw [signedQuotientCodegree_pullback,mul_div_mul_left _ _ (two_ne_zero : (2:ℂ) ≠ 0)] at h
  rw [← h]
  exact signed_character_integral C _ _

omit [Fintype (signedGrothendieckRing C →+* ℂ)] [Fintype (SimpleClass (Cover C))] in
theorem signed_codegree_of_fixed (χ : K) (fixed : ∀ σ : G, σ.toRingHom.comp χ = χ) :
    ∃ g : ℕ, 0 < g ∧ f χ = g := by
  obtain ⟨pos,real⟩ := signedQuotientCodegree_pos C χ
  obtain ⟨g,gp,hg⟩ := nat_of_fixed_real pos
    (by rw [real]; exact (signedQuotientCodegree_conditions C χ).2.choose)
    (fun σ => by rw [real,signedQuotientCodegree_conjugate,fixed])
  exact ⟨g,gp,by rw [← real,hg,Complex.ofReal_natCast]⟩

namespace SignedProfileData
variable {γ : G} (p : SignedProfileData C γ)

theorem ratio_of_fixed (χ : K) (fixed : ∀ σ : G, σ.toRingHom.comp χ = χ) :
    ∃ g : ℕ, 0 < g ∧ p.profile.a χ = g := by
  apply nat_of_fixed_real (p.profile.apos _) (p.profile.aint _)
  intro σ
  rw [p.profile.aaction,show p.profile.π σ χ = χ from fixed σ]

variable (sep : p.profile.Separated)
include sep

theorem character_mem (χ : K) (z : R) : χ z ∈ L := by
  refine mem_of_stabilizer (L) ((signed_character_integral C χ z).tower_top (A := ℚ))
    fun σ h => ?_
  have g : p.profile.π σ χ = χ := by
    apply sep
    · apply Complex.ofReal_injective
      rw [← p.profile.xaction]
      exact h _ (p.profile.xmem _)
    · apply Complex.ofReal_injective
      rw [← p.profile.qaction]
      exact h _ (p.profile.qmem _)
  exact DFunLike.congr_fun g z

theorem character_real (χ : K) (z : R) : conj (χ z) = χ z :=
  dimensionField_conjugates_real C ⟨_,p.character_mem sep χ z⟩ 1


theorem character_dual (χ : K) (i : I) :
    χ ((B) (fusionDualClass ℂ i)) = χ ((B) i) := by
  rw [← p.character_real sep χ ((B) i)]
  let h : (simpleClasses C (false,i)).rep ≅ positive C i := positiveRepIso C i
  have g := signedObjectDual C false i ≪≫ dualIso h
  rw [signedGrothendieckBasis_apply,signedGrothendieckBasis_apply,
    ← GrothendieckRing.of_iso h,← RingHom.comp_apply χ q,← RingHom.comp_apply χ q,
    ← character_dual_eq_conjugate]
  exact congrArg (χ.comp q) (GrothendieckRing.of_iso g)

theorem character_cross (χ ψ : K) (ne : χ ≠ ψ) :
    ∑ i, χ ((B) i) * ψ ((B) i) = 0 := by
  have h := signed_cross_character C χ ψ ne
  simp only [p.character_dual sep] at h
  exact h

theorem character_codegree (χ : K) : f χ = ∑ i, χ ((B) i) ^ 2 := by
  simp only [signedQuotientCodegree,p.character_dual sep,sq]

theorem character_comm (χ : K) (z : R) (σ τ : G) :
    σ (τ (χ z)) = τ (σ (χ z)) :=
  aut_comm_of_abelian (L) (p.character_mem sep χ z) _ _

end SignedProfileData
end CatLib.RankFive
