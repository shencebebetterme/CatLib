/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:43:56 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.LagrangianSubcategories
public import CatLib.FusionCategory.Pointed.PointedDualClasses
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Dimension.Commuting
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer

/-! # The Naidu–Nikshych correspondence for twisted quantum doubles -/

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

namespace TwistedDouble
attribute [local instance] repBraidedFusion
local notation "E" => braidedCenterEquivalence h n
local notation "S" => subcategoryClassification h n

/-- Self-centralizing subcategories on which the canonical twist,
read on graded fibers by the inverse equivalence, is trivial. -/
def IsLagrangian (D : ClosedSimpleClasses k (Rep h n)) : Prop :=
  D.centralizer = D ∧ ∀ M, D.property M →
    (centerRibbon h).θ.hom.app ((E).inverse.obj M) = 𝟙 _

attribute [local instance] Abelian.hasFiniteBiproducts

theorem isLagrangian_iff_dimension [Fintype (SimpleClass (Rep h n))]
    (D : ClosedSimpleClasses k (Rep h n)) :
    IsLagrangian h n D ↔ D ≤ D.centralizer ∧ D.fpDim = Fintype.card G ∧
      ∀ M, D.property M → (centerRibbon h).θ.hom.app ((E).inverse.obj M) = 𝟙 _ := by
  let : (E).functor.Additive := Functor.additive_of_preserves_binary_products _
  have nd := IsMugerNondegenerate.of_equivalence (E).functor
    (isMugerNondegenerate_center k)
  have d := D.fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [globalFPDim] at d
  constructor
  · rintro ⟨e,t⟩
    rw [e,← sq] at d
    exact ⟨e.ge,(sq_eq_sq₀ D.fpDim_pos.le (by positivity)).mp d,t⟩
  · rintro ⟨le,e,t⟩
    rw [← e,sq] at d
    have eq := mul_left_cancel₀ D.fpDim_pos.ne' d
    exact ⟨(le.eq_or_lt.resolve_right fun lt =>
      (ClosedSimpleClasses.strictMono_fpDim lt).ne eq.symm).symm,t⟩

theorem isLagrangian_iff (P : DoubleTriple ω) :
    IsLagrangian h n (S P) ↔ P.Alternating := by
  have cen : (S P).centralizer = S P ↔ (P.subcategory h).centralizer = P.subcategory h := by
    rw [subcategoryClassification_centralizer,P.centralizer_subcategory h n,
      (S).injective.eq_iff]
    exact (DoubleTriple.centerSubcategoryClassification h n).injective.eq_iff.symm
  rw [IsLagrangian,cen,← P.lagrangian_iff h n,ClosedSimpleClasses.IsRibbonLagrangian]
  apply and_congr_right
  intro _
  have test (M : Rep h n) :
      (S P).property M ↔ (P.subcategory h).property ((E).inverse.obj M) := by
    rw [subcategoryClassification_iff,P.subcategory_property h n]
  constructor
  · intro t X w
    let i := (E).unitIso.app X
    have eq := t _ ((test ((E).functor.obj X)).mpr ((P.subcategory h).property.prop_of_iso i w))
    apply (cancel_mono i.hom).mp
    have a := (centerRibbon h).θ.hom.naturality i.hom
    change i.hom ≫ (centerRibbon h).θ.hom.app _ = (centerRibbon h).θ.hom.app X ≫ i.hom at a
    rw [← a,eq]
    exact (Category.comp_id i.hom).trans (Category.id_comp i.hom).symm
  · exact fun t M w => t _ ((test M).mp w)

/-- Theorems 1.1 and 1.2 for the actual right-module category of the double. -/
def lagrangianClassification :
    {P : DoubleTriple ω // P.Alternating} ≃
    {D : ClosedSimpleClasses k (Rep h n) // IsLagrangian h n D} :=
  (S).subtypeEquiv fun P => (isLagrangian_iff h n P).symm

/-- Theorem 1.3. The class of a module category with pointed dual
determines a unique Lagrangian fusion subcategory, and conversely. -/
def pointedDualEquiv : PointedDualClasses h ≃
    {D : ClosedSimpleClasses k (Rep h n) // IsLagrangian h n D} :=
  (PointedDualClasses.alternatingEquiv h).trans (lagrangianClassification h n)

theorem pointedDualEquiv_model (M : PointedDualClasses h)
    {P : SubgroupDatum h} (s : P.Admissible) (w : M.val = Quotient.mk _ P.model) :
    (pointedDualEquiv h n M).val = S s.triple :=
  congrArg (S) ((M.parameters_eq_iff s).mpr w)

end TwistedDouble
end CatLib
