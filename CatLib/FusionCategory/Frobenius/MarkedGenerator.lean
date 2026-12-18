/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:03:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SelfDualReduction
public import CatLib.FusionCategory.Sphericalization.PivotalHeight
public import CatLib.FusionCategory.Sphericalization.SignedCharacterProjector

/-! # Choosing a self-dual lift of nontrivial degree

In the cover of a pivotal category the sign has nontrivial universal
degree. The two lifts of every self-dual simple are self-dual and have
the same squared norm. At least one of them has nontrivial degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => simpleClasses C

theorem signed_selfDual (b : Bool) (i : SimpleClass C) (e : i.rep ≅ i.repᘁ) :
    Nonempty ((L (b,i)).rep ≅ (L (b,i)).repᘁ) := by
  have eq : i = fusionDualClass ℂ i := by
    let := simple_rightDual ℂ i.rep
    change i = SimpleClass.of (i.repᘁ : C)
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
  let a := signedObjectIso C b i
  exact ⟨a ≪≫ eqToIso (congrArg (signedObject C b) eq) ≪≫ signedObjectDual C b i ≪≫ dualIso a⟩

theorem signed_square (b : Bool) (i : SimpleClass C) (u : i.rep ≅ (doubleDual C).obj i.rep) :
    pivotalDimension ℂ (coverPivotal C) (L (b,i)).rep ^ 2 = squaredNormOfIso ℂ u := by
  let j := BalancedCover.comparison (C := C)
  have iso : pivotalDimension ℂ (coverPivotal C) (L (b,i)).rep =
      pivotalDimension ℂ (coverPivotal C) (SphericalCover.uniform j b i.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm
      (pivotalDimension_iso _ (SphericalCover.signedRepIso j b i))
  rw [iso,coverPivotal_dimension,SphericalCover.uniform_component,
    squaredNormOfIso_independent ℂ u (j.app i.rep),squaredNorm_of_balanced ℂ (balanced_simple i.rep)]
  change ((quantumDimensionLinear ℂ i.rep) (SphericalCover.signScalar b • j.hom.app i.rep))^2 = _
  rw [map_smul]
  cases b <;> simp [SphericalCover.signScalar,quantumDimensionLinear,j]

theorem marked_lift (p : PivotalStructure C) (i : SimpleClass C) :
    ∃ b : Bool, (semisimpleUniversalGrading ℂ (Cover C)).degree (L (b,i)) ≠ 1 := by
  have nz : signDegree C ≠ 1 := by
    intro h
    exact (pivotal_iff_signDegree C).mp ⟨p⟩ (h.symm ▸ (commutator (markedGroup C)).one_mem)
  let γ := semisimpleUniversalGrading ℂ (Cover C)
  by_cases h : γ.degree (L (false,i)) = 1
  · refine ⟨true,?_⟩
    have eq : γ.degree (L (true,i)) = signDegree C * γ.degree (L (false,i)) :=
      (degree_opposite C false i).1
    rw [h,mul_one] at eq
    exact eq.trans_ne nz
  exact ⟨false,h⟩

/-- Either signed label has exactly four times the intrinsic quotient. -/
theorem signed_quotient_eq [Fintype (SimpleClass (Cover C))]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C) (b : Bool) :
    categoricalDimOfIso ℂ (simpleDoubleDualIso (C := Cover C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ (L (b,i))) =
      4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) := by
  let t := simpleDoubleDualIso (C := Cover C) ℂ
  let p := coverPivotal C
  have hs := coverPivotal_spherical C
  rw [intrinsic_eq_spherical t p hs,squaredNorm_eq_pivotal_sq p hs,signed_square b i (s i),
    globalPivotalDimension_twice C _ (coverPivotal_dimension C) s,mul_pow,mul_div_assoc]
  norm_num

attribute [local instance] ClosedSimpleClasses.fusionCategory

/-- A nonidentity degree in the ambient category persists in a full
fusion subcategory containing the simple. -/
theorem nontrivial_degree (S : ClosedSimpleClasses ℂ C) [Fintype (SimpleClass S.Category)]
    (x : SimpleClass S.Category) (i : SimpleClass C) (a : x.rep.obj ≅ i.rep)
    (nz : (semisimpleUniversalGrading ℂ C).degree i ≠ 1) :
    Nat.card (fusionUniversalGradingGroup ℂ S.Category) ≠ 1 := by
  let γ := semisimpleUniversalGrading ℂ C
  let δ : FusionGrading ℂ S.Category (semisimpleUniversalGradingGroup ℂ C) := {
    degree := fun y => γ.degree (S.simpleEquiv y).1
    mul_degree := by
      intro j k l h
      apply γ.mul_degree
      rw [GrothendieckRing.composition_coeff_ne_zero_iff ℂ (IsMultifusionCategory.semisimple ℂ),
        ← Module.finrank_pos_iff_exists_ne_zero (R := ℂ), Nat.pos_iff_ne_zero]
      change fusionMultiplicity ℂ _ _ _ ≠ 0
      rw [← S.multiplicity]
      exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
        ((fusion_coeff_ne_zero_iff ℂ j k l).mp h)) }
  have eq : (S.simpleEquiv x).1 = i := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨S.underlyingRepIso x ≪≫ a⟩
  intro card
  have sub := (Nat.card_eq_one_iff_unique.mp card).1
  have one : (fusionUniversalGrading ℂ S.Category).degree x = 1 := @Subsingleton.elim _ sub _ _
  have val : δ.lift _ ((fusionUniversalGrading ℂ S.Category).degree x) = γ.degree (S.simpleEquiv x).1 :=
    δ.lift_degree _ x
  rw [one,map_one,eq] at val
  exact nz val.symm

end CatLib.Frobenius.DeligneExchange
