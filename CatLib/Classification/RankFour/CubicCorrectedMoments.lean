module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicTraceEvaluation
public import CatLib.Classification.RankFour.FixedDimensions
public import CatLib.Classification.RankThree.Moments.SignMoments
public import CatLib.Classification.RankThree.Cubic.IndicatorValues

/-! # Correcting the cubic twist moment by the rational character -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
  [IsFusionCategory ℂ (Center E)] [Fintype (SimpleClass (Center E))]

/-- Expanding an even induction trace at a single simple of the base gives
the signed first power of the central dimensions. -/
theorem normalizedInductionTrace_restriction (p : PivotalStructure E) (h : p.IsSpherical)
    (i : SimpleClass E) (n : ℕ) :
    RankThree.normalizedInductionTrace p h n i =
      ∑ b : SimpleClass (Center E), (restrictionCoeff ℂ (Center.forget E) i b:ℂ) *
        (pivotalDimension ℂ p b.rep.1 / ∑ j : SimpleClass E,pivotalDimension ℂ p j.rep^2) *
        centerTwistSquare p h b^n := by
  let r := ribbonCenterOfSpherical ℂ p h
  let I := (inductionAdjunction (C:=E) ℂ).1
  let D := ∑ j : SimpleClass E,pivotalDimension ℂ p j.rep^2
  rw [RankThree.normalizedInductionTrace,RankThree.inductionTwistTrace,ribbonTrace_twist_pow,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [adjoint_multiplicity ℂ (inductionAdjunction (C:=E) ℂ).2,
    centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)]
  change _ * twistScalar ℂ r b^(2*n)*_/D = _*(_/D)*(twistScalar ℂ r b^2)^n
  rw [pow_mul]
  ring

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
open scoped CatLib.SelfDualSphericalization.Cover
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- Normalized unsquared central dimension in the spherical cover. -/
def cubicCentralDimension (B : SimpleClass (Center (Cover sd))) : ℂ :=
  pivotalDimension ℂ (coverPivotal sd) B.rep.1 / (2*signedSquaredDimension sd)

/-- Difference between positive and negative lifts in a restriction. -/
def cubicRestriction (B : SimpleClass (Center (Cover sd))) (i : Fin 4) : ℤ :=
  (restrictionCoeff ℂ (Center.forget (Cover sd)) (simpleClasses sd (false,e i)) B:ℤ) -
    restrictionCoeff ℂ (Center.forget (Cover sd)) (simpleClasses sd (true,e i)) B

/-- Even indicators at the two lifts of a simple, paired with their signs. -/
def cubicIndicatorDifference (n : ℕ) (i : Fin 4) : ℂ :=
  RankThree.normalizedInductionTrace (coverPivotal sd) (coverPivotal_spherical sd) n
      (simpleClasses sd (false,e i)) -
    RankThree.normalizedInductionTrace (coverPivotal sd) (coverPivotal_spherical sd) n
      (simpleClasses sd (true,e i))

/-- The difference of the two lift indicators is the central restriction
coefficient weighted by the unsquared dimension. -/
theorem cubicIndicatorDifference_expansion (n : ℕ) (i : Fin 4) :
    cubicIndicatorDifference sd e n i = ∑ B : SimpleClass (Center (Cover sd)),
      (cubicRestriction sd e B i:ℂ) * cubicCentralDimension sd B *
        centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) B^n := by
  rw [cubicIndicatorDifference,normalizedInductionTrace_restriction,normalizedInductionTrace_restriction,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro B _
  simp only [cubicRestriction,cubicCentralDimension,cover_dimension_eq_twice,Int.cast_sub,Int.cast_natCast]
  ring

/-- Any coefficient row on the signed simple classes gives a twist moment.
This applies in particular to the signed dimension plus the rational
character correction. -/
theorem cubic_weighted_indicator (v : Fin 4→ℂ) (n : ℕ) :
    (∑ B : SimpleClass (Center (Cover sd)),
      (∑ i,(cubicRestriction sd e B i:ℂ)*v i)*cubicCentralDimension sd B *
        centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) B^n) =
      ∑ i,v i*cubicIndicatorDifference sd e n i := by
  simp only [cubicIndicatorDifference_expansion,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro B _
  ring

omit [Fintype (SimpleClass C)] in
/-- The unit coordinate of the difference row is two at every even order. -/
theorem cubicIndicatorDifference_unit (hu : e 0=fusionUnitClass ℂ) (n : ℕ) :
    cubicIndicatorDifference sd e n 0=2 := by
  let u := fusionUnitClass (C:=C) ℂ
  have iso := signedObjectIso sd false u ≪≫ positiveUnitIso sd
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  have eq : simpleClasses sd (false,u)=fusionUnitClass ℂ := by
    change _=SimpleClass.of (𝟙_ (Cover sd))
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨iso⟩
  rw [cubicIndicatorDifference,hu,show simpleClasses sd (false,fusionUnitClass ℂ)=_ from eq,
    RankThree.normalizedInductionTrace_unit,RankThree.normalizedInductionTrace_sign]
  norm_num

end CatLib.RankFour
