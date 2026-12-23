/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:21:15 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Extension
public import CatLib.FusionCategory.Grading.UniversalInclusion
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # The kernel grading of the neutral component of a coarsening -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G]


variable [Fintype (SimpleClass C)] {Q : Type u} [Group Q]
  (γ : FusionGrading k C G) (f : G →* Q)
local notation "B" => FusionGrading.neutralClasses (coarsen γ f)
local notation "D₀" => FusionGrading.Component (coarsen γ f) 1

variable [Fintype (SimpleClass ((coarsen γ f).Component 1))]

def kernelGrading : FusionGrading k (D₀) f.ker where
  degree i := ⟨γ.degree ((B).simpleEquiv i).val,((B).simpleEquiv i).property⟩
  mul_degree i j l h := Subtype.ext (((B).restrictGrading γ).mul_degree i j l h)

local notation "δ" => kernelGrading γ f

theorem kernel_faithful (h : γ.IsFaithful) : (δ).IsFaithful := by
  intro a
  obtain ⟨j,hj⟩ := h a.val
  have mem : (B).mem j := by
    change f (γ.degree j) = 1
    rw [hj]
    exact a.property
  obtain ⟨i,hi⟩ := (B).simpleEquiv.surjective ⟨j,mem⟩
  exact ⟨i,Subtype.ext ((congrArg γ.degree (congrArg Subtype.val hi)).trans hj)⟩

theorem kernel_component (X : (coarsen γ f).Component 1) :
    (δ).component k (D₀) 1 X ↔ γ.component k C 1 X.obj := by
  constructor
  · rintro h j ⟨u,nz⟩
    obtain ⟨i,hi⟩ := (B).simpleEquiv.surjective ⟨j,X.property j ⟨u,nz⟩⟩
    have a : ((B).simpleEquiv i).1 = j := congrArg Subtype.val hi
    subst j
    let b := (B).underlyingRepIso i
    have t : (δ).degree i = 1 := h i ⟨(B).property.homMk (b.inv ≫ u),by
      intro z
      have eq : b.inv ≫ u = 0 := congrArg (fun v : i.rep ⟶ X => v.hom) z
      exact nz ((cancel_epi b.inv).mp (by rw [eq,comp_zero]))⟩
    exact congrArg Subtype.val t
  · rintro h i ⟨u,nz⟩
    apply Subtype.ext
    let b := (B).underlyingRepIso i
    change γ.degree ((B).simpleEquiv i).1 = 1
    apply h
    refine ⟨b.hom ≫ u.hom,fun z => nz (ObjectProperty.hom_ext _ ?_)⟩
    change u.hom = 0
    rw [← cancel_epi b.hom,z,comp_zero]

theorem kernel_centers :
    HaveEquivalentCenters k ((δ).Component 1) (γ.Component 1) := by
  let F := ((δ).component k (D₀) 1).ι ⋙ (B).property.ι
  let P := γ.component k C 1
  have mem (X) : P (F.obj X) := (kernel_component γ f X.obj).mp X.property
  let J := P.lift F mem
  let monoJ : J.Monoidal := monoidalLift P F mem
  let : J.EssSurj := by
    constructor
    intro X
    let Y : D₀ := ⟨X.obj,fun i hi => (congrArg f (X.property i hi)).trans (map_one f)⟩
    exact ⟨⟨Y,(kernel_component γ f Y).mpr X.property⟩,⟨Iso.refl _⟩⟩
  let : J.IsEquivalence :=
    { full := inferInstance, faithful := inferInstance, essSurj := inferInstance }
  let : J.asEquivalence.functor.Monoidal := monoJ
  let : J.asEquivalence.functor.Linear k := ⟨fun u r => P.hom_ext (F.map_smul r u)⟩
  exact HaveEquivalentCenters.ofTensorEquivalence J.asEquivalence

end CatLib.FusionSeries
