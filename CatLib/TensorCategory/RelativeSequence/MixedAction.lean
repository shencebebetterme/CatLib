/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:38:27 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualRealization
public import CatLib.TensorCategory.Module.PostcompositionExact
public import CatLib.TensorCategory.Module.ExactPairTensor

/-! # Restricted postcomposition on mixed module functor categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
namespace RightExactModuleFunctor

variable (k : Type l) [Field k] {A M : Type*} (W : Type*)
    [Category.{v} A] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A]
    [Abelian M] [Linear k M]
    [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction A W]

/-- A separator detects maps of right exact module functors. -/
theorem faithful_evaluation {X : M} (sep : IsSeparator X) :
    (evaluation k A W X).Faithful where
  map_injective {Y Z} {f g} h := by
    let : PreservesFiniteColimits Y.obj.toFunctor := Y.property.1
    let : Y.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ Y.property.1
    have gen : GeneratesByFiniteSums X := fun m => ⟨_, _, FiniteRightAdjoint.epi_basisDesc k X m sep⟩
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact TensorPresentation.natTrans_ext X gen h

end RightExactModuleFunctor

namespace RelativeSequence.DualModel

variable {k : Type l} [Field k] {A B M W : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {E : Type*} [Category.{v} E] [FiniteTensorCategory k E]
    (d : DualModel k B W E)

local notation "R" => RightExactModuleFunctor A M W k

/-- Restricted postcomposition. The target is exact over B, with no
exactness assumption over the subcategory A. -/
theorem mixed (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W) :
    letI := RestrictAction.action i W
    letI := RestrictAction.linearOfTensorFunctor i W k
    letI := RightExactModuleFunctor.abelian k A M W
    letI := d.monoidal
    letI := RestrictAction.action (d.equiv.functor ⋙ dualTensorFunctor k i W) R
    LinearModuleCategory E R k := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  let := RightExactModuleFunctor.abelian k A M W
  let := RightExactModuleFunctor.finiteAbelian k A M W
  let := d.monoidal
  let := d.additive
  let := d.linear
  let F := d.equiv.functor ⋙ dualTensorFunctor k i W
  let := RestrictAction.action F R
  let := finiteMultitensorOfExact k ew
  obtain ⟨X,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  obtain ⟨_,_⟩ := RightExactModuleFunctor.evaluation_exact k W ex X
  let := faithful_evaluation k W (A := A) sep
  let add (H : R) : (actionRight E H).Additive :=
    { map_add := by
        intro Y Z f g
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        change Functor.whiskerLeft H.obj.toFunctor (F.map (f + g)).unmop.hom.hom = _
        rw [F.map_add]
        rfl }
  let lin (H : R) : (actionRight E H).Linear k :=
    inferInstanceAs ((F ⋙ unmopFunctor _ ⋙ precompose W H).Linear k)
  have h (H : R) (S : ShortComplex E) (hS : S.ShortExact) :
      (S.map (actionRight E H)).ShortExact := by
    apply ShortExact.reflects_shortExact_of_faithful (evaluation k A W X)
    obtain ⟨_,_⟩ := DualModuleCategory.actionRight_exact k ew (H.obj.toFunctor.obj X)
    exact hS.map_of_exact (d.equiv.functor ⋙
      actionRight (DualModuleCategory B W k) (H.obj.toFunctor.obj X))
  exact {
    additive_left Y := inferInstanceAs (postcompose M (F.obj Y).unmop).Additive
    linear_left Y := inferInstanceAs ((postcompose M (F.obj Y).unmop).Linear k)
    linear_right := lin
    leftExact_right H := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
      fun S hs => ⟨(h H S hs).exact, (h H S hs).mono_f⟩
    rightExact_right H := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
      fun S hs => ⟨(h H S hs).exact, (h H S hs).epi_g⟩ }

end RelativeSequence.DualModel
end CatLib
