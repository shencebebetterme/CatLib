/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:02:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianOrbit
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
  TwistedGradedVec.braidedFusionCenter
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

namespace TwistedGradedVec

theorem centerRibbon_positive {ω : G → G → G → ℂˣ} (h : IsAssociatorCocycle ω) :
    PositiveRibbon (centerRibbon h) := by
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_sum,
    ← fpDim_center_underlying (k := ℂ) i.rep,TwistedGradedVec.fpDim_eq_sum]
  simp

open SubgroupDatum
local notation "V" => Untwisted ℂ G
local notation "Z" => Center (Untwisted ℂ G)
local notation "A" => BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))
local notation "Sub" => ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))

def grassmannian (G : Type) [Group G] [Fintype G] :
    SubMulAction (BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)))
      (ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))) where
  carrier := {S | S.IsRibbonLagrangian (centerRibbon (trivialTwist ℂ G))}
  smul_mem' a _ s := ClosedSimpleClasses.IsRibbonLagrangian.smul (centerRibbon_positive _) s a

theorem RepCopy.lagrangian {S : ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))}
    (s : RepCopy S) : S ∈ grassmannian G := by
  obtain ⟨F,br,add,tens,full,lag,t⟩ := s.presentation
  have e : S.property = F.essImage := funext fun X => propext (t X)
  let r := centerRibbon (trivialTwist ℂ G)
  change S.IsRibbonLagrangian r
  constructor
  · apply eq_of_properties
    intro X
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,e,← lag.2]
  · intro X w
    let L := Deequivariantization.algebra F
    have twist : r.θ.hom.app L.X = 𝟙 L.X :=
      (centerRibbon_positive _).twist_eq_id (Deequivariantization.functionAlgebra_connectedEtale F)
    apply FusionCenter.hom_ext_from_simple ℂ
    intro i f
    by_cases z : f = 0
    · simp [z]
    have p := (Deequivariantization.simple_image_iff_functions F i.rep).mp
      ((t _).mp ((S.simple_rep i).mpr (w i ⟨f,z⟩)))
    obtain ⟨g,hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp p
    let := mono_of_nonzero_from_simple hg
    have u : r.θ.hom.app i.rep = 𝟙 i.rep := by
      apply (cancel_mono g).mp
      have a : g ≫ r.θ.hom.app L.X = r.θ.hom.app i.rep ≫ g := r.θ.hom.naturality g
      rw [← a,twist]
      exact (Category.comp_id g).trans (Category.id_comp g).symm
    have a : f ≫ r.θ.hom.app X = r.θ.hom.app i.rep ≫ f := r.θ.hom.naturality f
    rw [a,u]
    exact (Category.id_comp f).trans (Category.comp_id f).symm

/-- The distinguished orbit L₀(G) as a stable subset. -/
def representationOrbit (G : Type) [Group G] [Fintype G] :
    SubMulAction (BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)))
      (ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))) where
  carrier := {S | RepCopy S}
  smul_mem' a _ s := RepCopy.smul s a

theorem representationOrbit_le : representationOrbit G ≤ grassmannian G :=
  fun _ s => RepCopy.lagrangian s

instance representationOrbit_pretransitive : MulAction.IsPretransitive (A) (representationOrbit G) where
  exists_smul_eq S T := by
    obtain ⟨a,e⟩ := RepCopy.transitive S.property T.property
    exact ⟨a,Subtype.ext e⟩

end TwistedGradedVec
end CatLib
