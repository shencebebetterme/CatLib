module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.Classification.RankThree.Cubic.CyclotomicTrace

/-! # Indicator fields of the actual central induction traces -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.RankTwo
namespace CatLib.RankThree
attribute [local instance] centerRigid
variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    [IsFusionCategory ℂ (Center E)]

/-- Every normalized even induction trace in the cubic argument belongs
to the cyclotomic field of the actual twist degree. -/
theorem normalizedInductionTrace_mem_indicatorField (p : PivotalStructure E) (h : p.IsSpherical)
    (m : ℕ) (i : SimpleClass E) : normalizedInductionTrace p h m i ∈ indicatorField ℂ m :=
  normalized_inductionTwist_mem p h (FusionCenter.ribbonCenterOfSpherical ℂ p h) (centerBraidingTwist_induced p) i.rep (2*m)

end CatLib.RankThree
