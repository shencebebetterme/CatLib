/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:18:02 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticDiscriminant
public import CatLib.Classification.RankFour.QuadraticConductorCharacter
public import CatLib.FusionCategory.Sphericalization.DimensionFieldConductor
public import CatLib.FusionCategory.Frobenius.FPCodegree
public import CatLib.NumberTheory.QuadraticFourier

/-! # Conductor estimates for the two signed pairs

The nontrivial character of the quadratic field detects differences of
reciprocal formal codegrees. In the signed part it sees both nontrivial
orbits. In the ordinary part we retain just the two Perron conjugates.

This derives the estimates of §5 used for quadratic descent in S. Palcoux,
*Grothendieck rings of rank 5*, §6.2.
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
local notation "πq" => quotientMap (signClass C + 1)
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

local notation "L" => dimensionField C
local notation "π₂" => (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5))
open QuadraticCharacter

namespace QuadraticRows
variable (r : QuadraticRows C)
local notation "m" => r.p.profile
local notation "ρ" => r.τ.toRingEquiv

open scoped IntermediateField
open RankFour.QuadraticConductor

private theorem fourier_action {k N : ℕ} [NeZero N] (sf : Squarefree k) (large : 1 < k)
    (rm : (Real.sqrt k:ℂ) ∈ L) (anti : ρ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ))
    (level : L ≤ ℚ⟮ZMod.stdAddChar (1:ZMod N)⟯) :
    ∃ ξ : DirichletCharacter ℂ N, fundamentalDiscriminant k ∣ ξ.conductor ∧
      ∀ (v : (ZMod N)ˣ) (σ : ℂ ≃+* ℂ),
      σ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(v:ZMod N).val →
      ∃ π : Equiv.Perm Bool, (∀ b, BoolSign.signScalar b = ξ v * BoolSign.signScalar (π b)) ∧
        ∀ (b : Bool) (z : L), σ (embeddings ρ b z) = embeddings ρ (π b) z := by
  let ζ := ZMod.stdAddChar (1:ZMod N)
  have root := stdAddChar_one_primitive N
  have lift (v : (ZMod N)ˣ) : ∃ σ : G, σ ζ = ζ^(v:ZMod N).val :=
    root.exists_aut (root.pow_of_coprime _ (ZMod.val_coe_unit_coprime v))
  choose γ power using lift
  obtain ⟨ξ,quad,even,act,abs⟩ := quadratic_character_of_cyclotomic r.deg (by omega : 0 < k)
    rm r.τ anti level (fun v => (γ v).toRingEquiv) power
  refine ⟨ξ,fundamentalDiscriminant_dvd_character_conductor ξ quad even sf large abs,?_⟩
  intro v σ hv
  have eq (z : ℂ) (hz : z ∈ L) : σ z = γ v z :=
    aut_eq_of_generator ℚ⟮ζ⟯ rfl (σ := σ.toRatAlgEquiv) (τ := γ v)
      (hv.trans (power v).symm) z (level hz)
  obtain ⟨π,wt,h⟩ := orbit_of_sign r.pair (act v)
  refine ⟨π,wt,fun b z => (eq _ ?_).trans (h b _ z.property)⟩
  cases b
  · exact z.property
  · exact (trace_conjugate r.pair z.property).1

private def perron (b : Bool) : GrothendieckRing C →+* ℂ :=
  (embeddings ρ b).toRingHom.comp (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))

private theorem perron_codegree (b : Bool) :
    (dualCodegree (r.perron b))⁻¹ = embeddings ρ b (r.x 0:ℂ) := by
  rw [perron,dualCodegree_comp,Frobenius.Tower.OrbitDegree.fp_codegree]
  change (embeddings ρ b (F:ℂ))⁻¹ = _
  rw [← map_inv₀,← Complex.ofReal_inv,← r.x0]

private theorem move : ρ (r.x 0:ℂ) ≠ (r.x 0:ℂ) := by
  rw [show ρ (r.x 0:ℂ) = (r.x 1:ℂ) from r.xaction 0,Ne,Complex.ofReal_inj]
  exact r.x01.ne'

private theorem perron_injective : Function.Injective r.perron := by
  intro i j h
  have v := congrArg (fun x => (dualCodegree x)⁻¹) h
  simp only [r.perron_codegree] at v
  cases i <;> cases j
  · rfl
  · exact (r.move v.symm).elim
  · exact (r.move v).elim
  · rfl


private theorem fourier_value {z : ℂ} {x y : ℝ} (first : z⁻¹ = (x:ℂ))
    (back : ρ (x:ℂ) = (y:ℂ)) :
    ‖∑ b, BoolSign.signScalar b * (embeddings ρ b z)⁻¹‖^2 = (x-y)^2 := by
  rw [norm_inv_sum,← map_inv₀,first,back,← Complex.ofReal_sub]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem ordinary_value :
    ∑ i, ‖∑ b, BoolSign.signScalar b * (embeddings ρ b (dualCodegree (r.perron i)))⁻¹‖^2 =
      2 * (r.x 1 - r.x 0)^2 := by
  have v0 : (dualCodegree (r.perron false))⁻¹ = (r.x 0:ℂ) := r.perron_codegree false
  have v1 : (dualCodegree (r.perron true))⁻¹ = (r.x 1:ℂ) :=
    (r.perron_codegree true).trans (r.xaction 0)
  rw [Fintype.sum_bool,r.fourier_value v0 (r.xaction 0),r.fourier_value v1 (r.xaction 1)]
  change (r.x 1 - r.x 0)^2 + (r.x 0 - r.x 1)^2 = _
  ring

private theorem signed_value :
    ∑ i, ‖∑ b, BoolSign.signScalar b * (embeddings ρ b (f (r.χ i)))⁻¹‖^2 =
      2 * ((r.q 1 - r.q 0)^2 + (r.q 3 - r.q 2)^2) := by
  have inv (i : Fin 5) : (f (r.χ i))⁻¹ = (r.q i:ℂ) := by
    rw [← r.codeg_eq,← Complex.ofReal_inv,codeg,inv_inv]
  have w (i : Fin 5) := r.fourier_value (inv i) (r.qaction i)
  simp only [Fin.sum_univ_five,w,show π₂ 0 = 1 from rfl,show π₂ 1 = 0 from rfl,
    show π₂ 2 = 3 from rfl,show π₂ 3 = 2 from rfl,show π₂ 4 = 4 from rfl]
  ring

/-- Combined and individual estimates, all normalized to the field
discriminant. -/
theorem fourier {k : ℕ} (sf : Squarefree k) (large : 1 < k)
    (rm : (Real.sqrt k:ℂ) ∈ L) (anti : ρ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ)) :
    let c := fundamentalDiscriminant k
    2 * (r.x 1 - r.x 0)^2 + (r.q 1 - r.q 0)^2 + (r.q 3 - r.q 2)^2 ≤ 4/c ∧
    (r.x 1 - r.x 0)^2 ≤ (c.gcd 4:ℝ)/c ∧
    (r.q 1 - r.q 0)^2 + (r.q 3 - r.q 2)^2 ≤ (c.gcd 4:ℝ)/c := by
  let := fusionCategory_center ℂ (Cover C)
  let : Finite (SimpleClass (Center (Cover C))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover C)))
  let N := ribbonTwistLevel (ribbonCenterOfSpherical ℂ (P) (S))
  obtain ⟨ξ,dvd,act⟩ := r.fourier_action sf large rm anti
    (dimensionField_le_center_twistLevel C (stdAddChar_one_primitive N))
  obtain ⟨joint,minus,plus⟩ := quotient_conductor_bounds C (embeddings ρ)
    (embeddings_injective (r.xmem 0) r.move) r.perron r.perron_injective r.χ r.χ_injective
    ξ BoolSign.signScalar weight_norm act
  simp only [r.ordinary_value,r.signed_value,Fintype.card_bool,Nat.cast_ofNat] at joint minus plus
  have cp := Nat.pos_of_ne_zero ξ.conductor_ne_zero
  have disc : (0:ℝ) < fundamentalDiscriminant k := by exact_mod_cast Nat.pos_of_dvd_of_pos dvd cp
  have ratio := gcd_div_le_of_dvd 4 cp dvd
  refine ⟨le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) disc
    (show (fundamentalDiscriminant k:ℝ) ≤ ξ.conductor by exact_mod_cast Nat.le_of_dvd cp dvd)),le_trans ?_ ratio,le_trans ?_ ratio⟩
  · rw [show (4:ℝ)*2/ξ.conductor = 2*(4/ξ.conductor) by ring] at joint
    linarith only [joint]
  · linarith only [plus]
  · linarith only [minus]

end QuadraticRows
end CatLib.RankFive
