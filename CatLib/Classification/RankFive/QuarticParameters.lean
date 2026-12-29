/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:23:42 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticProfile
public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.Classification.RankFive.QuarticSector

/-! # Parameters of the quartic obstruction

The fixed ordinary row has codegree at least four. On an invertible
simple every conjugate Perron character takes value one. The remaining
character would have to take value one minus its codegree. This violates
the Perron bound, so the category is perfect.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
variable {γ : G}

omit [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)] in
/-- Quartic degree excludes nontrivial invertibles before descent. -/
theorem quartic_perfect (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 4) : Subsingleton (Skeleton C)ˣ := by
  let := Fintype.ofFinite Γ
  obtain ⟨ρ,_,fix,a,h⟩ := quartic_rational rank irr deg
  have lo := four_le_ordinary_four rank irr deg ρ fix a h
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  suffices Nat.card (Skeleton C)ˣ = 1 from (Nat.card_eq_one_iff_unique.mp this).1
  rw [← pointed_order,Fintype.card_eq_one_iff]
  refine ⟨⟨_,(ClosedSimpleClasses.invertibles ℂ C).unit⟩,fun i => Subtype.ext ?_⟩
  change i.val = u
  by_contra ne
  have one := fusionFPDim_rep_of_invertible ℂ i.val i.property
  have col := quartic_unit_column rank irr deg (σ) (dimensionFieldLift_apply C) ρ fix i.val
  simp only [one,Complex.ofReal_one,map_one,one_div,ite_eq_right ne,
    quartic_mass rank irr deg (σ) (dimensionFieldLift_apply C) ρ fix,h] at col
  have val : ρ (GrothendieckRing.of i.val.rep) = 1 - (a : ℂ) := by
    field_simp at col
    linear_combination col
  have bd := norm_character_le_positive ρ (fusionFPCharacter ℂ)
    (fun j => by rw [fusionFPCharacter_of]; exact fusionFPDim_rep_pos ℂ j) i.val.rep
  rw [val,fusionFPCharacter_of,one] at bd
  have z := ((neg_le_abs (1 - (a : ℂ)).re).trans (Complex.abs_re_le_norm _)).trans bd
  rw [Complex.sub_re,Complex.one_re,Complex.natCast_re] at z
  linarith [(show (4 : ℝ) ≤ a by exact_mod_cast lo)]

/-- The complementary ordinary and signed codegrees and their integral ratio. -/
structure QuarticDeficit (C : Type*) [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (Cover C))]
    [Fintype (signedGrothendieckRing C →+* ℂ)] (γ : ℂ ≃ₐ[ℚ] ℂ)
    extends SignedDeficit C γ where
  degree : Module.finrank ℚ (dimensionField C) = 4
  ψ : signedGrothendieckRing C →+* ℂ
  out : ψ ∈ toSignedDeficit.profile.orbitᶜ
  fixed : ∀ τ : ℂ ≃ₐ[ℚ] ℂ, τ.toRingHom.comp ψ = ψ
  a : ℕ
  b : ℕ
  r : ℕ
  low : 4 ≤ a
  positive : 0 < r
  product : b = a * r
  ordinary : toSignedDeficit.profile.x ψ = (a : ℝ)⁻¹
  signed : signedQuotientCodegree C ψ = b

theorem SignedDeficit.quartic (p : SignedDeficit C γ)
    (deg : Module.finrank ℚ (dimensionField C) = 4) :
    Nonempty (QuarticDeficit C γ) := by
  let := Fintype.ofFinite Γ
  obtain ⟨ρ,_,fix,a,ha⟩ := quartic_rational p.rank p.irrational deg
  have lo := four_le_ordinary_four p.rank p.irrational deg ρ fix a ha
  obtain ⟨ψ,out,fixed⟩ := p.signed_complement deg
  have ho := (out ψ).mpr rfl
  obtain ⟨b,bp,hb⟩ := signed_codegree_of_fixed ψ fixed
  obtain ⟨r,rp,hr⟩ := p.ratio_of_fixed ψ fixed
  have hx : p.profile.x ψ = (a : ℝ)⁻¹ := by
    apply Complex.ofReal_injective
    rw [p.complement_x deg ho ρ fix,ha,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hq : p.profile.q ψ = (b : ℝ)⁻¹ := by
    change conjugateMass C γ ψ = _
    apply Complex.ofReal_injective
    rw [conjugateMass_eq,hb,map_natCast,Complex.ofReal_inv,Complex.ofReal_natCast]
  refine ⟨⟨p,deg,ψ,ho,fixed,a,b,r,lo,rp,?_,hx,hb⟩⟩
  have prod := p.profile.qa ψ
  rw [hr,hx,hq] at prod
  have ap : 0 < a := by omega
  have ap' : (0 : ℝ) < a := by positivity
  have bp' : (0 : ℝ) < b := by positivity
  field_simp at prod
  exact_mod_cast (show (b : ℝ) = a * (r : ℝ) from by linarith)

end CatLib.RankFive
