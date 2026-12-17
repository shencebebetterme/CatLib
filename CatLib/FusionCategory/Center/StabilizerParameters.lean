/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:36:21 +08:00
-/
module

public import CatLib.GroupTheory.OuterCohomology
public import CatLib.FusionCategory.Center.RepresentationInduction
public import CatLib.Models.GradedVec.Twist.InductionKernel
public import CatLib.Models.GradedVec.Twist.ScalarTensorators

/-! # Cohomological parameters of the representation stabilizer -/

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
namespace TwistedGradedVec
open BraidedAutEquivClass
open SubgroupDatum ScalarCocycle
local notation "V" => Untwisted ℂ G
local notation "Z" => Center (Untwisted ℂ G)
local notation "A" => BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))
local notation "Sub" => ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))
local notation "H²" => ScalarH2 G ℂˣ
local notation "Δ" => inductionClass (G := G)
local notation "π₂" => classes G ℂˣ
local notation "S₀" => Subtype.val (canonicalCopy G)
local notation "Stab" => MulAction.stabilizer (BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))) (Subtype.val (canonicalCopy G))

theorem mem_stabilizer_iff_parameters (a : A) :
    a ∈ (Stab) ↔ ∃ (p : MulAut G) (j : scalarCocycles G ℂˣ), a = inductionClass p j := by
  rw [mem_stabilizer_iff_induced]
  constructor
  · rintro ⟨F,m,e,d,l,rfl⟩
    obtain ⟨p,j,h⟩ := exists_scalarAuto F
    exact ⟨p,j,(induce_eq_iff ℂ _ _).mpr (h.whiskerLeft _)⟩
  · rintro ⟨p,j,rfl⟩
    exact ⟨scalarAuto p j,inferInstance,inferInstance,inferInstance,inferInstance,rfl⟩

def scalarInduction (G : Type) [Group G] [Fintype G] :
    scalarCocycles G ℂˣ →* BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)) :=
  MonoidHom.mk' (inductionClass 1) (by
    intro j l
    rw [inductionClass_mul,one_mul]
    rfl)

def permInduction (G : Type) [Group G] [Fintype G] :
    MulAut G →* BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)) :=
  MonoidHom.mk' (fun p => inductionClass p⁻¹ 1) (by
    intro p q
    rw [inductionClass_mul,mul_inv_rev,one_mul]
    rfl)

def secondInduction (G : Type) [Group G] [Fintype G] :
    ScalarH2 G ℂˣ →* BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)) :=
  (classes G ℂˣ).liftOfRightInverse (Function.surjInv classes_surjective)
    (Function.surjInv_eq classes_surjective) ⟨scalarInduction G, by
      intro j h
      exact (inductionClass_eq_one_iff 1 j).mpr ⟨⟨1,(map_one _).symm⟩,h⟩⟩

theorem secondInduction_apply (j : scalarCocycles G ℂˣ) :
    secondInduction G (π₂ j) = inductionClass 1 j := by
  unfold secondInduction
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

def outerInduction (G : Type) [Group G] [Fintype G] :
    OuterAut G →* BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)) :=
  QuotientGroup.lift _ (permInduction G) (by
    rintro _ ⟨x,rfl⟩
    exact (inductionClass_eq_one_iff _ _).mpr ⟨⟨x⁻¹,(map_inv _ _).symm⟩,map_one _⟩)

theorem outerInduction_apply (p : MulAut G) :
    outerInduction G (outer G p) = inductionClass p⁻¹ 1 := rfl

theorem induction_product (p : MulAut G) (j : scalarCocycles G ℂˣ) :
    secondInduction G (π₂ j) * outerInduction G (outer G p) = inductionClass p⁻¹ j := by
  rw [secondInduction_apply,outerInduction_apply,inductionClass_mul,mul_one]
  change inductionClass p⁻¹ (j * 1) = _
  rw [mul_one]

theorem induction_conj (p : OuterAut G) :
    (secondInduction G).comp (outerAction G ℂˣ p).toMonoidHom =
      (MulAut.conj (outerInduction G p)).toMonoidHom.comp (secondInduction G) := by
  obtain ⟨p,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := G)).range) p
  ext c
  obtain ⟨j,rfl⟩ := classes_surjective c
  change secondInduction G (outerAction G ℂˣ (outer G p) (π₂ j)) =
    outerInduction G (outer G p) * secondInduction G (π₂ j) * (outerInduction G (outer G p))⁻¹
  rw [outerAction_apply,eq_mul_inv_iff_mul_eq,induction_product,
    outerInduction_apply,secondInduction_apply,inductionClass_mul,one_mul,one_mul]

end TwistedGradedVec
end CatLib
