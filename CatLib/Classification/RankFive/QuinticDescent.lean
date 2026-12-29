/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:47:54 +08:00
-/
module

public import CatLib.Classification.RankFive.QuinticSeparation
public import CatLib.Classification.RankFive.DyadicCover
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # Quintic descent without a braiding

The two character tables are conjugates of their respective dimension
rows. The signed table separates modulo two. Since the multiplication
laws agree there, the ordinary table has the same property. The
central sign power moments therefore identify their codegrees in
characteristic zero. This proves the quintic step of S. Palcoux,
*Grothendieck rings of rank 5*, §6.4.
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
open FusionCenter.Restriction SphericalCharacter GrothendieckRing
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)
local notation "E" => f (e)

namespace SignedProfileData
variable {γ : G} (p : SignedProfileData C γ)
    (l : Fin 5 ≃ (signedGrothendieckRing C →+* ℂ)) (r : Fin 5 ≃ SimpleClass C)
    (deg : Module.finrank ℚ (dimensionField C) = 5)
    (r0 : r 0 = fusionUnitClass ℂ)

local notation "U" => (Matrix.of (fun (i j : Fin 5) => l i ((B) (r j))))
local notation "W" => (fun j k t => signedCoefficient C (r j) (r k) (r t))


variable (σ : Fin 5 → G) (act : ∀ i, (σ i).toRingHom.comp (signedDimensionCharacter C) = l i)
local notation "H" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
local notation "X" => (fun i => RingHom.comp (RingEquiv.toRingHom (AlgEquiv.toRingEquiv (σ i))) (H))
local notation "T" => (Matrix.of (fun (i j : Fin 5) => X i (of (SimpleClass.rep (r j)))))

omit [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)] in
private theorem fp_square (i : Fin 5) :
    (σ i) ((F) : ℂ) = ∑ j, (T) i j ^ 2 := by
  rw [fusionGlobalFPDim_eq_sum,← r.sum_comp,Complex.ofReal_sum,map_sum]
  simp only [Complex.ofReal_pow,map_pow,Matrix.of_apply,RingHom.comp_apply,
    fusionFPCharacter_of,Complex.ofRealHom_eq_coe]
  rfl

include p act in
private theorem fp_injective : Function.Injective (X) := by
  intro i j eq
  have same := congrArg dualCodegree eq
  have h (k : Fin 5) : dualCodegree (X k) = (σ k) ((F) : ℂ) := by
    rw [← Frobenius.Tower.OrbitDegree.fp_codegree]
    simp only [dualCodegree,map_sum,map_mul]
    rfl
  rw [h,h] at same
  have t (k) : p.profile.π (σ k) p.profile.unit = l k := act k
  apply l.injective
  apply p.profile.x_unique (p.profile.in_orbit.mpr ⟨σ i,t i⟩)
  apply Complex.ofReal_injective
  rw [← t i,← t j,← p.profile.xaction,← p.profile.xaction]
  change (σ i) (inductionMass C (e) : ℂ) = (σ j) (inductionMass C (e) : ℂ)
  rw [inductionMass_unit,Complex.ofReal_inv,map_inv₀,map_inv₀,same]

include p r0 act in
private theorem ordinary_orbit_table : IntegralCharacterTable (dimensionField C) (T)
    (fun i j k => (categoryTable ℂ r i j k : ℤ)) where
  mem i j := by
    rw [Matrix.of_apply,RingHom.comp_apply,RingHom.comp_apply,fusionFPCharacter_of,
      Complex.ofRealHom_eq_coe]
    exact aut_mem_of_normal (dimensionField C) (p.mem _) (σ i)
  integral i j := grothendieck_character_isIntegral (X i) (of (r j).rep)
  one i := by
    rw [Matrix.of_apply,r0,of_iso (fusionUnitClassRepIso ℂ),of_unit,map_one]
  orth i k ne := by
    have t := Codegree.cross_character (X i) (X k)
    rw [ite_eq_right ((p.fp_injective l σ act).ne ne),← r.sum_comp] at t
    simp only [← character_dual_eq_conjugate] at t
    simp only [RingHom.comp_apply,fusionFPCharacter_of,fusionFPDim_dual_rep] at t
    simpa only [Matrix.of_apply,RingHom.comp_apply,fusionFPCharacter_of] using t
  mul i j k := by
    rw [Matrix.of_apply,Matrix.of_apply,← map_mul,← of_tensor,of_eq_sum_simples ℂ,
      ← r.sum_comp]
    simp [zsmul_eq_mul,categoryTable,fusionMultiplicity]

include p deg in
theorem quintic_conjugate (rank : Fintype.card (SimpleClass C) = 5) :
    ∃ τ : G, τ (E) = ((F) : ℂ) := by
  obtain ⟨l,l0⟩ := p.profile.numbering (p.full.trans rank)
  let w := Fintype.equivFinOfCardEq rank
  let r := (Equiv.swap 0 (w u)).trans w.symm
  have r0 : r 0 = u := by simp [r]
  choose σ act using p.orbit_row l deg
  obtain ⟨π,h⟩ := cover_codegrees_match_of_separated (dimensionField C) r r0
    (p.ordinary_orbit_table l r r0 σ act) (p.signed_orbit_table l r deg r0)
    (p.signed_orbit_separated l r deg r0) (fun i => σ i ((F) : ℂ)) (fun i => f (l i))
    (fp_square r σ) (p.signed_orbit_square l r deg)
  have eq : σ (π 0) ((F) : ℂ) = E := (h 0).trans (congrArg (f) l0)
  exact ⟨(σ (π 0)).symm,by rw [← eq,AlgEquiv.symm_apply_apply]⟩

end SignedProfileData
end CatLib.RankFive
