/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:45:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionPair
public import CatLib.TensorCategory.Module.RelativeFamilyActions
public import CatLib.TensorCategory.RelativeSequence.MarkedOrbit
public import CatLib.TensorCategory.RelativeSequence.InducedLineator
public import CatLib.TensorCategory.RelativeSequence.DualTranslations

/-! # Precomposition coordinates for the mixed category of module functors -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical CategoryTheory.Prod
open RightExactModuleFunctor ExteriorRight
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe v

variable {k : Type v} [Field k] [IsAlgClosed k] {A B M N W L Q U : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [Category.{v} W] [Category.{v} L] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
    [(ExtensionLift.orbit i I).IsEquivalence]
    (a : DualModel k A M Q)
    (V : DeligneTensorProduct.{v,v+1} k L M W)
    (S : DeligneTensorProduct.{v,v+1} k Q L U)
local notation "H" => RightExactModuleFunctor B N W k
local notation "R" => InducedModule.restriction i I (P := W)
local notation "K" => ExtensionLift.lift i I

omit [IsAlgClosed k] [FiniteAbelianCategory k N] [LinearModuleCategory B N k] in
/-- If a family restricts to the exterior product on the kernel, then
precomposing it by the lifted dual action realizes the Deligne product. -/
theorem mixedPair (ex : IsExactModuleAction A M) (G : L ⥤ H)
    (r : letI := RestrictAction.action i W; (R).IsEquivalence)
    (v : letI := RestrictAction.action i W
         G ⋙ (R) ⋙ (rightExactModuleFunctor A M W k).ι ⋙ ModuleFunctor.forget ≅
           Functor.curry.obj V.tensor.obj) :
    ∃ e : U ≌ H, e.functor.Linear k ∧ Nonempty
      (S.tensor.obj ⋙ e.functor ≅ ExtensionLift.pair (a.equiv.functor ⋙ (K)) G) := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  let := a.linear
  let E := a.equiv.trans (unmopEquiv _)
  let : E.functor.Linear k := inferInstanceAs ((a.equiv.functor ⋙ unmopFunctor _).Linear k)
  let J := G ⋙ (R)
  let j := ofFamily (J ⋙ (rightExactModuleFunctor A M W k).ι) v
  let p : J ≅ j.inclusion := ofFamilyIso (V := V) J v
  obtain ⟨e,lin,⟨φ⟩⟩ := j.comparison E S ex
  let Z := ExtensionLift.pair (a.equiv.functor ⋙ (K)) G
  let u : Z ⋙ (R) ≅ j.exterior E := ExtensionLift.pairIso i I a.equiv.functor G ≪≫
    ExtensionLift.pairCongr a.equiv.functor p
  let t := (R).asEquivalence
  let : t.functor.Linear k := by
    let := RestrictAction.action i N
    exact (inferInstance : (RestrictAction.restrictionExact i N W k ⋙ precompose W I).Linear k)
  let := CategoryTheory.Equivalence.inverseLinear k t
  refine ⟨e.trans t.symm,(inferInstance : (e.functor ⋙ t.inverse).Linear k),⟨?_⟩⟩
  exact (Functor.associator S.tensor.obj e.functor t.inverse).symm ≪≫
    Functor.isoWhiskerRight (φ ≪≫ u.symm) t.inverse ≪≫
    Functor.associator Z t.functor t.inverse ≪≫
    Functor.isoWhiskerLeft Z t.unitIso.symm ≪≫ Z.rightUnitor

end CatLib.RelativeSequence
