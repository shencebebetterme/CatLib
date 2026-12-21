/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:02:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianOrbit
public import CatLib.FusionCategory.Dimension.GaussTransfer
public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Witt.CenterPositivity
public import CatLib.FusionCategory.Finiteness.BraidedAutomorphisms
public import CatLib.Models.GradedVec.Twist.LagrangianSubcategories
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! # The categorical Lagrangian Grassmannian -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
  TwistedGradedVec.braidedFusionCenter ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {G : Type} [Group G] [Fintype G]
open BraidedAutEquivClass

theorem ClosedSimpleClasses.IsRibbonLagrangian.smul {C : Type*} [Category* C]
    [BraidedFusionCategory ℂ C] {r : RibbonStructure C} (hr : PositiveRibbon r)
    {S : ClosedSimpleClasses ℂ C} (s : S.IsRibbonLagrangian r) (a : BraidedAutEquivClass ℂ C) :
    (a • S).IsRibbonLagrangian r := by
  suffices w : ∀ b : BraidedAutEquivClass ℂ C, (pullback b S).IsRibbonLagrangian r by
    have e : pullback a⁻¹ S = a • S := by
      apply (pullback a⁻¹).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact (inv_smul_smul a S).symm
    rw [← e]
    exact w _
  intro b
  refine Quotient.inductionOn b fun F => ?_
  change (ClosedSimpleClasses.comapEquivalence ℂ F.equiv S).IsRibbonLagrangian r
  constructor
  · rw [ClosedSimpleClasses.centralizer_comapEquivalence,s.1]
  · intro X w
    apply F.equiv.functor.map_injective
    rw [hr.map_app hr F.equiv.functor F.equiv.fullyFaithfulFunctor]
    exact (s.2 _ ((ClosedSimpleClasses.comapEquivalence_property ℂ F.equiv S X).mp w)).trans
      (F.equiv.functor.map_id X).symm

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]

/-- For the canonical integral ribbon, trivial twist on a symmetric
subcategory is equivalent to the Tannakian condition. -/
theorem ClosedSimpleClasses.ribbonLagrangian_iff_tannakian {C : Type 1} [CategoryTheory.Category.{0} C]
    [BraidedFusionCategory 𝕜 C] {r : RibbonStructure C} (hr : IntegralPerronRibbon 𝕜 r)
    (S : ClosedSimpleClasses 𝕜 C) :
    S.IsRibbonLagrangian r ↔ S.centralizer = S ∧ S.Tannakian := by
  let := SimpleClass.fintype 𝕜 C
  have trace (i : SimpleClass C) : ribbonSimpleDimensionOver 𝕜 r i =
      twistScalar 𝕜 r i * drinfeldDimension 𝕜 i.rep :=
    r.toBraidingTwist.pivotal_eq_mul_drinfeld _ _ (twistScalar_smul_id 𝕜 r i).symm
  constructor
  · rintro ⟨e,h⟩
    let := S.inheritedSymmetry e.ge
    let := SymmetricFusionCategory.ofExisting 𝕜 S.Category
    refine ⟨e,(S.tannakian_iff e.ge).mpr ?_⟩
    apply IsPositiveSymmetricOver.isTannakian
    intro v
    let i := (S.simpleEquiv v).val
    obtain ⟨n,_,hd⟩ := hr i
    have u := h i.rep ((S.simple_rep i).mpr (S.simpleEquiv v).property)
    have t : twistScalar 𝕜 r i = 1 :=
      smul_left_injective 𝕜 (id_nonzero _)
        ((twistScalar_smul_id 𝕜 r i).trans (u.trans (one_smul 𝕜 _).symm))
    rw [trace,t,one_mul] at hd
    let a := S.underlyingRepIso v
    have eq : drinfeldDimension 𝕜 i.rep = drinfeldDimension 𝕜 v.rep.obj :=
      quantumDimension_conjugate 𝕜 a _ _ (drinfeldIso_natural a.hom)
    refine ⟨n,?_⟩
    rw [symmetricDimension_eq_drinfeldDimension,← drinfeldDimension_map 𝕜 S.property.ι]
    exact eq.symm.trans hd
  · rintro ⟨e,t⟩
    refine ⟨e,fun X hx => ?_⟩
    let := S.inheritedSymmetry t.1
    have pos : IsPositiveSymmetricOver 𝕜 S.Category :=
      fun v => ((S.tannakian_iff t.1).mp t).symmetricDimension_nat v.rep
    apply FusionCenter.hom_ext_from_simple 𝕜
    intro i f
    by_cases z : f = 0
    · simp [z]
    let Y : S.Category := ⟨i.rep,(S.simple_rep i).mpr (hx i ⟨f,z⟩)⟩
    obtain ⟨n,hn,dn,fp⟩ := pos.exists_dim_pos Y (by
      intro zero
      exact Simple.not_isZero i.rep (S.property.ι.map_isZero zero))
    rw [symmetricDimension_eq_drinfeldDimension,← drinfeldDimension_map 𝕜 S.property.ι] at dn
    rw [← fusionFPDim_map 𝕜 S.property.ι (fun U V => (Functor.Monoidal.μIso S.property.ι U V).symm)
      (Functor.Monoidal.εIso S.property.ι).symm] at fp
    obtain ⟨m,hm,dm⟩ := hr i
    have nm : n = m := by exact_mod_cast (fp.symm.trans hm)
    subst m
    change drinfeldDimension 𝕜 i.rep = _ at dn
    rw [trace,dn] at dm
    have t₁ := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : 𝕜) ≠ 0)
      (dm.trans (one_mul _).symm)
    have a : f ≫ r.θ.hom.app X = r.θ.hom.app i.rep ≫ f := r.θ.hom.naturality f
    rw [a,← twistScalar_smul_id 𝕜 r i,t₁,one_smul]
    exact (CategoryTheory.Category.id_comp f).trans (CategoryTheory.Category.comp_id f).symm

theorem ClosedSimpleClasses.IsRibbonLagrangian.smul_over {C : Type 1} [CategoryTheory.Category.{0} C]
    [BraidedFusionCategory 𝕜 C] {r : RibbonStructure C} (hr : IntegralPerronRibbon 𝕜 r)
    {S : ClosedSimpleClasses 𝕜 C} (s : S.IsRibbonLagrangian r) (a : BraidedAutEquivClass 𝕜 C) :
    (a • S).IsRibbonLagrangian r := by
  let := SimpleClass.fintype 𝕜 C
  suffices w : ∀ b : BraidedAutEquivClass 𝕜 C, (pullback b S).IsRibbonLagrangian r by
    have e : pullback a⁻¹ S = a • S := by
      apply (pullback a⁻¹).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact (inv_smul_smul a S).symm
    rw [← e]
    exact w _
  intro b
  refine Quotient.inductionOn b fun F => ?_
  change (ClosedSimpleClasses.comapEquivalence 𝕜 F.equiv S).IsRibbonLagrangian r
  rw [ClosedSimpleClasses.ribbonLagrangian_iff_tannakian hr]
  refine ⟨by rw [ClosedSimpleClasses.centralizer_comapEquivalence,s.1],?_⟩
  have e : ClosedSimpleClasses.comapEquivalence 𝕜 F.equiv S = S.comapTensor F.equiv.functor :=
    eq_of_properties fun X => (ClosedSimpleClasses.comapEquivalence_property 𝕜 F.equiv S X).trans
      (S.comapTensor_property F.equiv.functor X).symm
  rw [e]
  exact ((S.ribbonLagrangian_iff_tannakian hr).mp s).2.comap F.equiv.functor

namespace TwistedGradedVec

theorem centerRibbon_positive {ω : G → G → G → ℂˣ} (h : IsAssociatorCocycle ω) :
    PositiveRibbon (centerRibbon h) := by
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_sum,
    ← fpDim_center_underlying (k := ℂ) i.rep,TwistedGradedVec.fpDim_eq_sum]
  simp

theorem centerRibbon_perron {ω : G → G → G → 𝕜ˣ} (h : IsAssociatorCocycle ω) :
    IntegralPerronRibbon 𝕜 (centerRibbon h) := by
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver,centerDimension_eq_sum,
    ← fpDim_center_underlying (k := 𝕜) i.rep,TwistedGradedVec.fpDim_eq_sum]
  simp only [← Nat.cast_sum]
  exact ⟨_,rfl,rfl⟩

open SubgroupDatum
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
local notation "A" => BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))
local notation "Sub" => ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))

def grassmannian (G : Type) [Group G] [Fintype G] :
    SubMulAction (BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G)))
      (ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))) where
  carrier := {S | S.IsRibbonLagrangian (centerRibbon (trivialTwist 𝕜 G))}
  smul_mem' a _ s := ClosedSimpleClasses.IsRibbonLagrangian.smul_over (centerRibbon_perron _) s a

theorem RepCopy.lagrangian {S : ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))}
    (s : RepCopy S) : S ∈ grassmannian (𝕜 := 𝕜) G := by
  obtain ⟨F,br,add,tens,full,lag,t⟩ := s.presentation
  have e : S.property = F.essImage := funext fun X => propext (t X)
  let r := centerRibbon (trivialTwist 𝕜 G)
  change S.IsRibbonLagrangian r
  rw [ClosedSimpleClasses.ribbonLagrangian_iff_tannakian (centerRibbon_perron _)]
  constructor
  · apply eq_of_properties
    intro X
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,e,← lag.2]
  · let := symmetricFusionStructure 𝕜 G
    let j : LinearBraidedEmbedding 𝕜 (FDRep 𝕜 G) (Z) :=
      { F := F, ff := Functor.FullyFaithful.ofFullyFaithful F }
    have eq : S = FusionImage.classes 𝕜 F j.ff := eq_of_properties fun X =>
      (t X).trans (FusionImage.property 𝕜 F j.ff X).symm
    rw [eq]
    exact ClosedSimpleClasses.tannakian_image j lag.1

/-- The distinguished orbit L₀(G) as a stable subset. -/
def representationOrbit (G : Type) [Group G] [Fintype G] :
    SubMulAction (BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G)))
      (ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))) where
  carrier := {S | RepCopy S}
  smul_mem' a _ s := RepCopy.smul s a

theorem representationOrbit_le : representationOrbit (𝕜 := 𝕜) G ≤ grassmannian (𝕜 := 𝕜) G :=
  fun _ s => RepCopy.lagrangian s

instance representationOrbit_pretransitive : MulAction.IsPretransitive (A) (representationOrbit (𝕜 := 𝕜) G) where
  exists_smul_eq S T := by
    obtain ⟨a,e⟩ := RepCopy.transitive S.property T.property
    exact ⟨a,Subtype.ext e⟩

end TwistedGradedVec
end CatLib
