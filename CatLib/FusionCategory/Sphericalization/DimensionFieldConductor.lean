/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:05:48 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicConductorBounds
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.NumberTheory.CyclotomicFieldCharacters
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # Conductor bounds for characters of the intrinsic dimension field

A character of the Galois group of the dimension field pulls back to an even
Dirichlet character at the actual twist level of the sphericalization center.
Its Fourier sums involve only the Galois action on the dimension field.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit BalancedCover
  CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "K" => dimensionField C
local notation "G" => ((dimensionField C) ≃ₐ[ℚ] (dimensionField C))

/-- The squared absolute Fourier coefficient of the reciprocal of a field
element, as a sum over the actual Galois group. -/
def dimensionFieldFourierWeight (η : G →* ℂˣ) (x : K) : ℝ :=
  let := dimensionField_finite C
  let := Fintype.ofFinite G
  ‖∑ g : G, (η g : ℂ) * (g x : ℂ)⁻¹‖^2

variable [Fintype (SimpleClass (Cover C))] [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))]
local notation "p" => coverPivotal C
local notation "r" => ribbonCenterOfSpherical ℂ p (coverPivotal_spherical C)
local notation "N" => ribbonTwistLevel r
local notation "ζ" => ZMod.stdAddChar (1 : ZMod N)

/-- The dimension field lies in the cyclotomic field of the actual twist
level, with any choice of its primitive root. -/
theorem dimensionField_le_center_twistLevel {z : ℂ} (root : IsPrimitiveRoot z N) :
    K ≤ ℚ⟮z⟯ := by
  let per := (ribbonTwistLevel_dvd_iff r N).mp (dvd_refl N)
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have val : pivotalDimension ℂ p (positive C i) = simpleDimension C i := coverPivotal_dimension C _
  rw [←val]
  exact (indicatorValueField_eq_adjoin_root root).le
    (pivotalDimension_mem_twistLevelField p (coverPivotal_spherical C) r (centerBraidingTwist_induced p) per _)

/-- The finite-level quotient is surjective, even, and realizes every lift of the given cyclotomic power. -/
theorem exists_dimensionGaloisQuotient :
    ∃ φ : (ZMod N)ˣ →* G, Function.Surjective φ ∧ φ (-1)=1 ∧
      ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ), τ ζ=ζ^(u:ZMod N).val →
        ∀ x : K, (φ u x : ℂ) = τ x := by
  let := dimensionField_finite C
  let := dimensionField_isAbelianGalois C
  let root := stdAddChar_one_primitive N
  exact cyclotomic_restriction_to_real_field root K (dimensionField_le_center_twistLevel C root)
    (fun x => dimensionField_conjugates_real C x 1)

/-- The Galois quotient of the unit group at the actual twist level. -/
def dimensionGaloisQuotient : (ZMod N)ˣ →* G := (exists_dimensionGaloisQuotient C).choose

theorem dimensionGaloisQuotient_surjective : Function.Surjective (dimensionGaloisQuotient C) :=
  (exists_dimensionGaloisQuotient C).choose_spec.1

theorem dimensionGaloisQuotient_neg_one : dimensionGaloisQuotient C (-1) = 1 :=
  (exists_dimensionGaloisQuotient C).choose_spec.2.1

theorem dimensionGaloisQuotient_apply (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (power : τ ζ = ζ ^ (u : ZMod N).val) (x : K) :
    (dimensionGaloisQuotient C u x : ℂ) = τ x :=
  (exists_dimensionGaloisQuotient C).choose_spec.2.2 u τ power x

/-- The inverse pullback accounts for the action on the Fourier weights
under left translation of the Galois index. -/
def dimensionDirichletCharacter (η : G →* ℂˣ) : DirichletCharacter ℂ N :=
  MulChar.ofUnitHom ((η.comp (dimensionGaloisQuotient C))⁻¹)

theorem dimensionDirichletCharacter_apply (η : G →* ℂˣ) (u : (ZMod N)ˣ) :
    dimensionDirichletCharacter C η u = (η (dimensionGaloisQuotient C u) : ℂ)⁻¹ := by
  rw [dimensionDirichletCharacter,MulChar.ofUnitHom_coe]
  exact Units.val_inv_eq_inv_val _

theorem dimensionDirichletCharacter_even (η : G →* ℂˣ) : (dimensionDirichletCharacter C η).Even := by
  change dimensionDirichletCharacter C η ((-1 : (ZMod N)ˣ) : ZMod N) = 1
  rw [dimensionDirichletCharacter_apply,dimensionGaloisQuotient_neg_one,map_one,Units.val_one,inv_one]

/-- The combined and signed conductor bounds for every character of the
intrinsic dimension field. The numerical weights use the ordinary and signed
formal codegrees as elements of that field. -/
theorem dimensionField_character_conductor_bounds {O I : Type*} [Fintype O] [Fintype I]
    (χ : O ↪ (GrothendieckRing C →+* ℂ)) (ψ : I ↪ (signedGrothendieckRing C →+* ℂ))
    (η : G →* ℂˣ) :
    let c := (dimensionDirichletCharacter C η).conductor
    let plus := ∑ o, dimensionFieldFourierWeight C η
      ⟨dualCodegree (χ o),ordinaryCodegree_conjugate_mem_dimensionField (χ o) 1⟩
    let minus := ∑ i, dimensionFieldFourierWeight C η
      ⟨signedQuotientCodegree C (ψ i),signedQuotientCodegree_mem C (ψ i)⟩
    minus + 2*plus ≤ 4*Module.finrank ℚ K / c ∧
      minus ≤ Module.finrank ℚ K * ((c.gcd 4 : ℝ) / c) ∧
      plus ≤ Module.finrank ℚ K * ((c.gcd 4 : ℝ) / c) := by
  let := dimensionField_finite C
  let := dimensionField_isAbelianGalois C
  let := Fintype.ofFinite G
  choose σ extension using fun g : G => extend_complex_embedding K ((K).val.comp g.toAlgHom)
  have ext (g : G) (x : K) : σ g (x : ℂ) = (g x : ℂ) := extension g x
  have distinct : Function.Injective (fun g : G => (σ g).toRingEquiv.toRatAlgEquiv.toAlgHom.comp (K).val) := by
    intro g h eq
    ext x
    exact (ext g x).symm.trans ((DFunLike.congr_fun eq x).trans (ext h x))
  have unit (g : G) : ‖(η g : ℂ)‖=1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := orderOf g)
    · have eq := congrArg (fun a : G => (η a : ℂ)) (pow_orderOf_eq_one g)
      simpa only [map_pow,map_one,Units.val_pow_eq_pow_val,Units.val_one] using eq
    · exact (isOfFinOrder_of_finite g).orderOf_pos.ne'
  have orbit (u : (ZMod N)ˣ) (τ : ℂ ≃+* ℂ) (hτ : τ ζ = ζ^(u:ZMod N).val) :
      ∃ π : Equiv.Perm G, (∀ g : G, (η g : ℂ) = dimensionDirichletCharacter C η u * (η (π g) : ℂ)) ∧
        ∀ (g : G) (x : K), τ (σ g x) = σ (π g) x := by
    let a := dimensionGaloisQuotient C u
    refine ⟨Equiv.mulLeft a,fun g => ?_,fun g x => ?_⟩
    · change (η g : ℂ) = dimensionDirichletCharacter C η u * (η (a*g) : ℂ)
      rw [dimensionDirichletCharacter_apply,map_mul,Units.val_mul,←mul_assoc]
      simp [a]
    · rw [ext,ext]
      exact (dimensionGaloisQuotient_apply C u τ.toRatAlgEquiv hτ (g x)).symm
  have bound := quotient_conductor_bounds C (fun g : G => (σ g).toRingEquiv) distinct χ χ.injective ψ ψ.injective
    (dimensionDirichletCharacter C η) (fun g : G => (η g : ℂ)) unit orbit
  let W (z : ℂ) := ‖∑ g : G, (η g : ℂ) * (σ g z)⁻¹‖ ^ 2
  have wt (x : K) : W x = dimensionFieldFourierWeight C η x := by
    dsimp only [W,dimensionFieldFourierWeight]
    simp_rw [ext]
  have card : Fintype.card G = Module.finrank ℚ K := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank]
  dsimp only at bound ⊢
  change (∑ i, W (signedQuotientCodegree C (ψ i))) + 2*(∑ o, W (dualCodegree (χ o))) ≤
      4*Fintype.card G / _ ∧ (∑ i, W (signedQuotientCodegree C (ψ i))) ≤ Fintype.card G * _ ∧
      (∑ o, W (dualCodegree (χ o))) ≤ Fintype.card G * _ at bound
  have plus (o : O) : W (dualCodegree (χ o)) =
      dimensionFieldFourierWeight C η ⟨dualCodegree (χ o),ordinaryCodegree_conjugate_mem_dimensionField (χ o) 1⟩ :=
    wt ⟨dualCodegree (χ o),ordinaryCodegree_conjugate_mem_dimensionField (χ o) 1⟩
  have minus (i : I) := wt ⟨_,signedQuotientCodegree_mem C (ψ i)⟩
  simpa only [card,plus,minus] using bound

end CatLib.IntrinsicSphericalization
