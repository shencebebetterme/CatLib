/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:00:22 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ReverseTensor
public import CatLib.FusionCategory.BimoduleFusion
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.FusionCategory.Dimension.AlgebraModuleDual
public import CatLib.TensorCategory.Module.BimodulePresentation

/-! # Dimension and simplicity of a bimodule from its carrier -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory Limits MonoidalOpposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (A : Mon C)
local notation "D" => DualModuleCategory C (RightModules A.X) k

variable [Simple (RightModules.regular A.X)] (sep : IsSeparableAlgebraObject A.X)
    (P : Bimod A A)

theorem fpDim_carrier :
    letI : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
    let irr := RightModules.indecomposable_of_simple_regular A.X
      (RightModules.semisimple_of_fusion k sep) (inferInstance)
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    fusionFPDim k P.X = fusionFPDim k P * fusionFPDim k A.X := by
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_simple_regular A.X
    (RightModules.semisimple_of_fusion k sep) (inferInstance)
  let := algebraModuleFusion k A sep irr
  let := (algebraModuleFusion k A sep irr).rigid
  let := FusionCategory.reverseTensor (C:=D) (k:=k)
  let := (FusionCategory.reverseTensor (C:=D) (k:=k)).rigid
  let := bimoduleFusion k A sep irr
  let := (bimoduleFusion k A sep irr).rigid
  let := (bimoduleFusion k A sep irr).monoidalPreadditive
  let E := bimoduleDualReverseEquivalence k A
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let H := E.trans (unmopEquiv (D))
  have m := fusionFPDim_map k E.functor (fun Y Z => (Functor.Monoidal.μIso E.functor Y Z).symm)
    (Functor.Monoidal.εIso E.functor).symm P
  have d : fusionFPDim k P = fusionFPDim k (H.functor.obj P) :=
    m.symm.trans (fusionFPDim_reverse k _)
  let u : ((H.functor.obj P).unmop.obj.toFunctor.obj (RightModules.regular A.X)).A ≅ P.X :=
    (Bimod.forget A (B:=A)).mapIso (ModuleFunctor.evaluateTensorIso P)
  have h := fpDim_evaluation k A irr sep (H.functor.obj P) (RightModules.regular A.X)
  exact ((fusionFPDim_iso k u).symm.trans h).trans (congrArg (· * fusionFPDim k A.X) d.symm)

theorem simple_of_carrier [Simple P.X] :
    letI : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
    let irr := RightModules.indecomposable_of_simple_regular A.X
      (RightModules.semisimple_of_fusion k sep) (inferInstance)
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    Simple P := by
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_simple_regular A.X
    (RightModules.semisimple_of_fusion k sep) (inferInstance)
  let := bimoduleFusion k A sep irr
  let E := Bimodule.actionModuleEquivalence A A
  let U := (leftActionMonad (RightModules A.X) A.X).forget
  let V := (rightModuleMonad A.X).forget
  let : Simple (V.obj (U.obj (E.functor.obj P))) := ‹Simple P.X›
  let := V.simple_of_simple_obj (U.obj (E.functor.obj P))
  let := U.simple_of_simple_obj (E.functor.obj P)
  exact E.functor.simple_of_simple_obj P

end CatLib.DualModuleCategory
