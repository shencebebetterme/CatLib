/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Two
public import CatLib.FusionCategory.Dimension.ReverseTensor

/-! # The exceptional ring on the right translations -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalOpposite HeckeRules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
attribute [local instance] mixedAbelian mixedFinite mixedFusion

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) {M : SemisimpleModuleModel.{0} ℂ C}
local notation "R" => RightExactModuleFunctor C M.carrier M.carrier ℂ

include h in
theorem joint_exceptional (hm : H.Lifts M .r2) :
    letI := finite_model M
    letI := M.nonzero
    letI := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
    letI := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
    ∃ e : Fin 7 ≃ SimpleClass R, categoryTable ℂ e = Exceptional.based ∧
      ∀ j, fusionFPDim ℂ (mop (e j).rep) = Row.r2.dim j := by
  let := finite_model M
  let := M.nonzero
  let := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
  let := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
  let := mixedFusion M
  let := (mixedFusion M).rigid
  obtain ⟨e,r,t,_⟩ := h.mixed_exceptional H hm
  let E := mopMopEquivalence R
  let f := e.trans (SimpleClass.equivOfEquivalence E)
  let a (i : Fin 7) : (f i).rep ≅ (e i).rep.unmop.unmop := SimpleClass.mapRepIso E.functor (e i)
  refine ⟨f,?_,fun j => ?_⟩
  · funext i j k
    refine (fusionMultiplicity_congr ℂ (a i) (a j) (a k)).trans ?_
    let W := unmopFunctor Rᴹᵒᵖ ⋙ unmopFunctor R
    let L := LinearEquiv.ofBijective (W.mapLinearMap ℂ (X := (e k).rep) (Y := (e i).rep ⊗ (e j).rep))
      (E.fullyFaithfulFunctor.map_bijective _ _)
    exact L.finrank_eq.symm.trans (congrFun (congrFun (congrFun t i) j) k)
  · exact (fusionFPDim_iso ℂ (a j).mop).trans
      ((fusionFPDim_reverse ℂ (e j).rep).symm.trans (r.dim j))

end CatLib.MoritaClassification.HeckeCenter
