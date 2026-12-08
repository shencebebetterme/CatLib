module

public import CatLib.FusionRing.CharacterNorm
public import CatLib.FusionCategory.Sphericalization.ComplexSignQuotient
public import CatLib.FusionCategory.Center.DualCodegreeColumns
public import CatLib.FusionCategory.Center.PerronTransfer

/-! # Galois units in the integral signed Grothendieck ring -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit BalancedCover CentralInvolution
open scoped Classical
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory centerRigid
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The trace pairing of a character on the integral signed simple basis. -/
def signedQuotientCodegree (χ : signedGrothendieckRing C →+* ℂ) : ℂ :=
  ∑ i, χ (signedGrothendieckBasis C i) * χ (signedGrothendieckBasis C (fusionDualClass ℂ i))

variable [Fintype (SimpleClass (Cover C))]
local notation "q" => quotientMap (signClass C + 1)

theorem signedQuotientCodegree_pullback (χ : signedGrothendieckRing C →+* ℂ) :
    dualCodegree (χ.comp q) = 2 * signedQuotientCodegree C χ := by
  apply characterCodegree_of_sectorValues (d := fun i => χ (signedGrothendieckBasis C i))
    (ε := SphericalCover.signScalar)
  · intro b
    cases b <;> norm_num [SphericalCover.signScalar]
  · intro b i
    cases b <;> simp [signedObject,signedGrothendieckBasis_apply,SphericalCover.signScalar]
    exact (congrArg χ (signedQuotient_opposite C (positive C i))).trans (map_neg _ _)

variable [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))]

/-- For every Galois conjugate of the dimension character, the restriction
of its central constituent is a unit after imposing the negative sign.
Every signed character evaluates this unit as the ratio of its formal
codegree to its conjugate. -/
theorem exists_signedGaloisUnit
    (comm : ∀ i j l : SimpleClass (Cover C), fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep) (σ : ℂ ≃+* ℂ) :
    ∃ B : ↥(inducedUnitSupport (C := Cover C)),
      HasTransferCharacter (coverPivotal C) B.1.rep (σ.toRingHom.comp (pivotalCharacter (coverPivotal C))) ∧
      IsUnit (q (GrothendieckRing.of B.1.rep.1)) ∧
      ∀ χ : signedGrothendieckRing C →+* ℂ, χ (q (GrothendieckRing.of B.1.rep.1)) =
        signedQuotientCodegree C χ / σ (signedQuotientCodegree C χ) := by
  let p := coverPivotal C
  obtain ⟨B,hB,col⟩ := exists_galois_dualCodegree_column p (coverPivotal_spherical C) σ
  obtain ⟨χ,sep⟩ := exists_full_character_family p comm
  let x := GrothendieckRing.of B.1.rep.1
  have inj : Function.Injective χ := by
    intro i j h
    by_contra ne
    obtain ⟨l,diff⟩ := sep i j ne
    exact diff (DFunLike.congr_fun h _)
  have unit : IsUnit x := by
    apply isUnit_of_character_quotients (simpleBasis ℂ) χ inj x dualCodegree σ
    · exact fun i he => (dualCodegree_positive (χ i)).ne' (congrArg Complex.re he)
    · intro i
      simpa only [dualCodegree,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,map_sum,map_mul] using col (χ i)
  refine ⟨B,hB,unit.map q,fun ξ => ?_⟩
  have h := col (ξ.comp q)
  simpa only [RingHom.comp_apply,signedQuotientCodegree_pullback,map_mul,map_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using h

/-- Equation (3.5) on the integral signed quotient. Every signed character
takes a strictly positive value on the same projected Perron constituent. -/
theorem exists_signedPerronColumn (f : GrothendieckRing (Cover C) →+* ℝ)
    (pos : ∀ i : SimpleClass (Cover C), 0 < f (GrothendieckRing.of i.rep)) :
    ∃ B : ↥(inducedUnitSupport (C := Cover C)),
      HasTransferCharacter (coverPivotal C) B.1.rep (Complex.ofRealHom.comp f) ∧
      ∀ χ : signedGrothendieckRing C →+* ℂ, ∃ A : ↥(inducedUnitSupport (C := Cover C)),
        HasTransferCharacter (coverPivotal C) A.1.rep (χ.comp q) ∧
        χ (q (GrothendieckRing.of B.1.rep.1)) =
          signedQuotientCodegree C χ * (f (GrothendieckRing.of A.1.rep.1) : ℂ) / (fusionGlobalFPDim (C := C) ℂ : ℂ) ∧
        (∃ t : ℝ, 0 < t ∧ χ (q (GrothendieckRing.of B.1.rep.1)) = (t : ℂ)) ∧
        IsTotallyPositiveAlgebraic (χ (q (GrothendieckRing.of B.1.rep.1))) ∧
        IsIntegral ℤ (χ (q (GrothendieckRing.of B.1.rep.1))) := by
  obtain ⟨B,hB,eval⟩ := perron_constituent_evaluations (coverPivotal C) (coverPivotal_spherical C) f pos
  refine ⟨B,hB,fun χ => ?_⟩
  obtain ⟨A,hA,val,positive⟩ := eval (χ.comp q)
  have allpos (ξ : signedGrothendieckRing C →+* ℂ) :
      ∃ t : ℝ, 0 < t ∧ ξ (q (GrothendieckRing.of B.1.rep.1)) = (t : ℂ) := by
    obtain ⟨_,_,_,h⟩ := eval (ξ.comp q)
    exact h
  refine ⟨A,hA,?_,positive,character_totallyPositive_of_positive_values (signedGrothendieckBasis C) _ allpos χ⟩
  rw [signedQuotientCodegree_pullback,globalFPDim_twice C,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc,mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at val
  exact val

end CatLib.IntrinsicSphericalization
