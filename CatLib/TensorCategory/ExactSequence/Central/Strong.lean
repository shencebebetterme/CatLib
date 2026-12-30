/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:49:31 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.TensorComparison
public import CatLib.TensorCategory.ExactSequence.Central.Tensor
public import CatLib.CategoryTheory.Abelian.PresentationIso

/-! # Strong monoidality of the central algebra comparison -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
variable [RigidCategory C]
local notation "H" => unitInternalHom a
open scoped CentralMonObj
local notation "K" => modules a
open Limits
variable [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "U" => Monad.forget (rightModuleMonad (A))

theorem tensorator_free (X : C) (Y : D) : IsIso (tensorator a (F.obj X) Y) := by
  refine isIso_tensorator_of_quotient a X Y _ ?_ ?_
  · rw [CentralMonObj.forget_tensorator]
    have h := ((U).mapIso (CentralMonObj.freeTensorIso (A) X ((K).obj Y))).isIso_hom
    change IsIso (CentralMonObj.freeTensorIso (A) X ((K).obj Y)).hom.f at h
    rw [CentralMonObj.freeTensorIso_hom] at h
    exact h
  · rw [CentralMonObj.forget_tensorator]
    exact quotient_tensorator a _ Y

variable [Abelian C] [Abelian D] [RigidCategory D] [MonoidalPreadditive D]
    [R.Faithful] [PreservesFiniteColimits R]

@[instance_reducible] def strong : (K).Monoidal := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  letI := lax a
  let : IsIso (ε (K)) := (unitIso a).isIso_hom
  let (X Y : D) : IsIso (μ (K) X Y) := by
    let t : (K) ⋙ tensorRight ((K).obj Y) ⟶ tensorRight Y ⋙ (K) := {
      app W := μ (K) W Y
      naturality _ _ f := μ_natural_left (K) f Y }
    suffices hi : IsIso ((U).map (μ (K) X Y)) from isIso_of_reflects_iso _ (U)
    let := (tensorRightAdjunction (ᘁY) Y).isRightAdjoint
    refine isIso_of_generating_epis («H» := tensorRight Y ⋙ R) (Functor.whiskerRight t (U)) ?_ X
    intro W
    let p := a.counit.app W
    refine ⟨_,p,inferInstance,?_,?_⟩
    · change Epi ((U).map ((K).map p ▷ (K).obj Y))
      have h := μ_natural_left (U) ((K).map p) ((K).obj Y)
      refine @epi_of_epi_fac _ _ _ _ _ _ _ _ ?_ h.symm
      rw [CentralMonObj.forget_tensorator]
      have : Epi (R.map p ▷ R.obj Y) := inferInstanceAs (Epi ((tensorRight (R.obj Y)).map (R.map p)))
      exact epi_comp (R.map p ▷ R.obj Y) _
    · have := tensorator_free a (R.obj W) Y
      exact inferInstanceAs (IsIso ((U).map (tensorator a (F.obj (R.obj W)) Y)))
  exact Functor.Monoidal.ofLaxMonoidal _

end TensorFunctor
end CatLib
