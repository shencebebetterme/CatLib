/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:37:26 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingCochain
public import CatLib.Models.GradedVec.Twist.DoubleSubcategoryOrder
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix

/-! # Lagrangian subcategories of twisted doubles

Self-centralization identifies the two normal subgroups. The canonical
twist then reads the diagonal of the resulting skew bicharacter.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {G k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)

/-- Self-centralizing and isotropic for the specified ribbon structure. -/
def ClosedSimpleClasses.IsRibbonLagrangian {K C : Type*} [Field K] [IsAlgClosed K]
    [Category* C] [BraidedFusionCategory K C] (S : ClosedSimpleClasses K C)
    (r : RibbonStructure C) : Prop :=
  S.centralizer = S ∧ ∀ X, S.property X → r.θ.hom.app X = 𝟙 X

namespace DoubleTriple

variable (P : DoubleTriple ω)
include n

theorem lagrangian_iff :
    (P.subcategory h).IsRibbonLagrangian (centerRibbon h) ↔ P.Alternating := by
  have test : (P.subcategory h).centralizer = P.subcategory h ↔ P.swap = P := by
    rw [centralizer_subcategory h n]
    exact (centerSubcategoryClassification h n).injective.eq_iff
  rw [ClosedSimpleClasses.IsRibbonLagrangian,test,P.subcategory_property h n]
  constructor
  · rintro ⟨e,t⟩
    have kh : P.K = P.H := congrArg DoubleTriple.H e
    refine ⟨e,fun a ha => ?_⟩
    have fa := (P.regular_support h n a).mpr ha
    apply (P.regular_actsBy h n ha (kh ▸ ha : a ∈ P.H)).unique _ fa
    intro v
    rw [← twist_on_flux,t _ (P.regular_mem h n),Units.val_one,one_smul]
    rfl
  · rintro ⟨e,t⟩
    have kh : P.K = P.H := congrArg DoubleTriple.H e
    refine ⟨e,fun X w => ?_⟩
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨a⟩
    apply ConcreteCategory.hom_ext
    intro v
    by_cases nz : HasFlux X a
    · obtain ⟨ha,act⟩ := w a nz
      have s := act a (kh ▸ ha) v
      rw [t a ha,Units.val_one,one_smul] at s
      exact (twist_on_flux h X a v).trans s
    · exact (not_nontrivial_iff_subsingleton.mp nz).elim _ _

/-- Naidu–Nikshych 1.1 and 1.2 in the braided center model, including
uniqueness of both the subgroup and the bicharacter. -/
def lagrangianClassification (n : IsNormalizedAssociator ω) :
    {P : DoubleTriple ω // P.Alternating} ≃
    {S : ClosedSimpleClasses k (Center (TwistedGradedVec ω h)) //
      S.IsRibbonLagrangian (centerRibbon h)} :=
  (centerSubcategoryClassification h n).subtypeEquiv fun P => (P.lagrangian_iff h n).symm

end DoubleTriple
end CatLib
