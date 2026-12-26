/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:32:31 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidedModelCategory
public import CatLib.Models.GradedVec.Twist.BraidedPushforward
public import CatLib.FusionCategory.Pointed.Braided.PrescribedDegrees

/-! # The category equivalence with finite pre-metric groups (EGNO 8.4.12) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory AbelianThreeCocycle GradedVec
universe u
variable {k : Type u} [Field k]

namespace AbelianThreeCocycle.FusionModel

instance : (traceFunctor (k := k)).Full where
  map_surjective {M N} f := by
    obtain ⟨F,add,lin,br,_,lines,_⟩ :=
      PointedBraiding.lift_on_lines M.cocycle N.cocycle f.val f.property
    let t : PointedBraidedFusion.Arrow M.category N.category := { F := F, additive := add, linear := lin, braided := br }
    exact ⟨Quotient.mk' t, Subtype.ext (@degreeMap_eq k M.G N.G _ _ _ M.cocycle N.cocycle F br.toMonoidal f.val lines)⟩

instance [IsAlgClosed k] : (inclusion (k := k)).IsEquivalence where
instance [IsAlgClosed k] : (traceFunctor (k := k)).IsEquivalence where

end AbelianThreeCocycle.FusionModel

namespace PointedBraidedFusion

/-- EGNO 8.4.12. Linear braided tensor functors modulo tensor natural
isomorphism correspond to all homomorphisms preserving the quadratic
forms. The classification works over an algebraically closed field of
arbitrary characteristic. -/
def classification (k : Type u) [Field k] [IsAlgClosed k] :
    PointedBraidedFusion k ≌ PreMetricGroup k :=
  (FusionModel.inclusion (k := k)).asEquivalence.symm.trans FusionModel.traceFunctor.asEquivalence

/-- On a presentation `Vec_G^(ω,c)`, the classification is canonically
isomorphic to the explicit functor with form `g ↦ c(g,g)` and degree map
induced by the images of homogeneous lines. -/
def classificationOnModels [IsAlgClosed k] :
    FusionModel.inclusion ⋙ (classification k).functor ≅ FusionModel.traceFunctor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (FusionModel.inclusion (k := k)).asEquivalence.unitIso.symm _ ≪≫
    Functor.leftUnitor _

end PointedBraidedFusion
end CatLib
