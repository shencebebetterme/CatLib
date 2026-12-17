/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionMarkovTrace
public import CatLib.FusionCategory.Indicators.SecondIndicatorAdditivity
public import CatLib.FusionCategory.Indicators.SecondIndicatorContraction
public import CatLib.FusionCategory.Indicators.SecondIndicatorUnitFamily
public import CatLib.FusionCategory.Sphericalization.TwistPowers

/-! # The squared-twist formula for a simple object

This is the second-order case of Ng and Schauenburg, Theorem 4.1.
The trace calculation uses the canonical right adjoint to central forgetting.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.FusionCenter
open scoped ComplexConjugate
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Compressing the square of the inverse central twist to the unit
summand and taking its pivotal trace gives the base indicator. -/
theorem secondIndicator_unitCoefficient (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (V : C) [Simple V] :
    let u := (t.θ.inv.app (centralInductionObj ℂ V)).f
    quantumDimension ℂ ((FusionCenter.endCounitSection ℂ V ≫ u ≫ u ≫ endCounit ℂ V) ≫ p.iso.hom.app V) =
      secondIndicator p V := by
  intro u
  by_cases h : Nonempty (V ≅ Vᘁ)
  · obtain ⟨e⟩ := h
    obtain ⟨a, b, ab, close⟩ := exists_normalized_indicator_forms p e
    have cut := inverseTwistSquare_unitCut ℂ p t ht V
    dsimp only at cut
    rw [unitFamily_dualSquare_of_normalized ℂ V e a b ab] at cut
    have eq := cut.trans close
    rw [quantumDimension_asHom ℂ] at eq
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    exact smul_left_injective ℂ (id_nonzero (𝟙_ C)) eq
  · rw [inverseTwistSquare_unitCut_nonselfDual ℂ p t ht V h, secondIndicator_of_not_selfDual p V h]

section Ribbon
variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- The inverse squared twist on the induction of V has trace
dim(C) times the second Frobenius–Schur indicator of V. -/
theorem induction_inverseTwistSquare_trace (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) [Simple V] :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z ((End.of (r.θ.inv.app Z) ^ 2).asHom) =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * secondIndicator p V := by
  intro Z
  rw [InductionTrace.ribbonMarkovTrace_simple p hs r ht]
  have eq := secondIndicator_unitCoefficient p r.toBraidingTwist ht V
  exact congrArg (_ * ·) (by simpa only [pow_two, End.mul_asHom, Center.comp_f, Category.assoc] using eq)

/-- The squared-twist trace identity for each simple of a spherical
complex fusion category, including every nonunit simple. -/
theorem induction_twistSquare_trace (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) [Simple V] :
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z ((End.of (r.θ.hom.app Z) ^ 2).asHom) =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * secondIndicator p V := by
  intro Z
  have inv := (conj_center_twist_pow p hs r ht Z 2).trans (induction_inverseTwistSquare_trace p hs r ht V)
  have fixed : conj (secondIndicator p V) = secondIndicator p V := by
    rcases secondIndicator_simple p V with e | e | e <;> simp [e]
  apply (starRingEnd ℂ).injective
  simpa only [map_mul, map_sum, map_pow, CatLib.sphericalDimension_real p hs, fixed] using inv
end Ribbon

attribute [local instance] centerRigid
/-- The canonical ribbon center satisfies the squared-twist identity
without a choice of ribbon structure or fusion structure on the center. -/
theorem spherical_induction_secondIndicator (p : PivotalStructure C) (hs : p.IsSpherical) (V : C) [Simple V] :
    letI := fusionCategory_center ℂ C
    let r := FusionCenter.ribbonCenterOfSpherical ℂ p hs
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z ((End.of (r.θ.hom.app Z) ^ 2).asHom) =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * secondIndicator p V := by
  let := fusionCategory_center ℂ C
  exact induction_twistSquare_trace p hs _ (centerBraidingTwist_induced p) V

/-- Ng–Schauenburg's second-indicator formula on an arbitrary object
of a spherical complex fusion category with its canonical ribbon center. -/
theorem spherical_induction_secondIndicator_all (p : PivotalStructure C) (hs : p.IsSpherical) (V : C) :
    letI := fusionCategory_center ℂ C
    let r := FusionCenter.ribbonCenterOfSpherical ℂ p hs
    let Z := centralInductionObj ℂ V
    ribbonTrace ℂ r Z ((End.of (r.θ.hom.app Z) ^ 2).asHom) =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * secondIndicator p V := by
  let := fusionCategory_center ℂ C
  exact induction_secondIndicator_of_simples p _ _ (fun i => spherical_induction_secondIndicator p hs i.rep) V

end CatLib
