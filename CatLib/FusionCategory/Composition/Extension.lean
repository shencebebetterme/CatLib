/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:14:42 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Centralizer
public import CatLib.FusionCategory.Composition.GroupSeries
public import CatLib.FusionCategory.Grading.PerfectTower

/-! # Composition steps from graded extensions -/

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
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G] [Fintype G]

theorem extension [Fintype (SimpleClass C)] [IsSimpleGroup G]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful) :
    Step (Witt.center k C) (factor G) (Witt.center k (γ.Component 1)) := by
  let I : LinearBraidedEmbedding k γ.neutralCarriers.FullSubcategory (Center C) :=
    { F := γ.neutralCarriers.ι, ff := γ.neutralCarriers.fullyFaithfulι }
  let p : LinearBraidedEmbedding k (FDRep k G) γ.neutralCarriers.FullSubcategory :=
    { F := γ.neutralRepresentation, ff := γ.neutralRepresentationFullyFaithful hf }
  exact step_of_centralizer (X := Witt.center k C) (Y := Witt.center k (γ.Component 1))
    I p γ.neutralCarriers_essImage_iff_centralizes (γ.neutralCenterEquivalence hf)

variable {Q : Type u} [Group Q]

def coarsen [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (f : G →* Q) : FusionGrading k C Q where
  degree i := f (γ.degree i)
  mul_degree i j l h := by rw [γ.mul_degree _ _ _ h,map_mul]

omit [CharZero k] in
theorem simple_grading [Fintype (SimpleClass C)] [Nontrivial G]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful) :
    ∃ (L : Type u) (_ : Group L) (_ : Fintype L) (_ : IsSimpleGroup L)
      (δ : FusionGrading k C L), δ.IsFaithful := by
  obtain ⟨L,g,t,s,f,p⟩ := simple_quotient (G := G)
  exact ⟨L,g,t,s,coarsen γ f,p.comp hf⟩

end CatLib.FusionSeries
