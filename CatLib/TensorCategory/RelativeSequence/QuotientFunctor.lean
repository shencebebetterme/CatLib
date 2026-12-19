/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:36:01 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RightComparison

/-! # The tensor quotient of the dual from a free restriction -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open FreeModulePresentation
variable {k : Type v} [Field k] {Q B L : Type*} {W : Type (v+1)}
    [Category.{v} Q] [Category.{v} B] [Category.{v} L] [Category.{v} W]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k B]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (T : DeligneTensorProduct.{v,v+1} k Q L W)
    (f : Qᴹᵒᵖ ⥤ B) [f.Monoidal] (K : L ⥤ W)
    (p : letI := RestrictAction.action f W
         FreeModulePresentation.pair Qᴹᵒᵖ K ≅ ((unmopFunctor Q).prod (𝟭 L)) ⋙ T.tensor.obj)


variable {E : Type*} [Category.{v} E] [FiniteTensorCategory k E]
    (b : DualModel k B W E)

/-- Restrict endofunctors along f, then identify the restricted action with
the canonical action on Q ⊠ L. -/
def quotient :
    letI := rightAction T
    E ⥤ DualModuleCategory Qᴹᵒᵖ W k := by
  letI := rightAction T
  let d : IdentityLineator.Comparison (rightAction T) :=
    ⟨RestrictAction.action f W,rightComparison T f K p⟩
  exact b.equiv.functor ⋙ dualTensorFunctor k f W ⋙
    reversedFunctor (IdentityLineator.mapExact d k)

local notation "F" => quotient T f K p b

instance quotient_monoidal :
    letI := rightAction T
    (F).Monoidal := by
  let := rightAction T
  let := b.monoidal
  unfold quotient
  infer_instance

instance quotient_linear :
    letI := rightAction T
    letI := additive T
    letI := linear T
    (F).Linear k := by
  let := rightAction T
  let := additive T
  let := linear T
  let := b.linear
  constructor
  intro X Y g r
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  change (b.equiv.functor.map (r • g)).unmop.hom.hom =
    (r • b.equiv.functor.map g).unmop.hom.hom
  rw [Functor.map_smul]

/-- Restricting the quotient to the slice recovers the action, including
the action on morphisms. -/
theorem quotient_restriction (lin : letI := b.evalAction; LinearModuleCategory E W k) :
    letI := rightAction T
    letI := b.evalAction
    letI := lin
    F ⋙ restriction T = action E T := by
  rfl

variable [FiniteAbelianCategory k L] [FiniteAbelianCategory k W]

theorem quotient_exact (lin : letI := b.evalAction; LinearModuleCategory E W k) :
    letI := rightAction T
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let := rightAction T
  let := b.evalAction
  let := lin
  have h := functor_exact (B := E) T
  let : PreservesFiniteLimits (F ⋙ restriction T) := h.1
  let : PreservesFiniteColimits (F ⋙ restriction T) := h.2.1
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ (restriction T),
    preservesFiniteColimits_of_reflects_of_preserves _ (restriction T)⟩


variable [IsAlgClosed k] {D : Type*} [Category.{v} D] [FiniteTensorCategory k D]
    (i : D ⥤ E) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]

include p in
/-- In the presence of an exact restriction action, the quotient satisfies
Definition 3.1(ii) in the canonical endofunctor category. -/
theorem quotient_sequence [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    (lin : letI := b.evalAction; LinearModuleCategory E W k) (tr : TransitiveAction D L) :
    letI := b.evalAction
    letI := lin
    Extends i T → IsExact i T →
    letI := rightAction T
    letI := additive T
    letI := linear T
    letI := (quotient_exact T f K p b lin).2
    letI := RestrictAction.action F W
    letI := RestrictAction.linear_of_endofunctors F
    IsDominant F ∧ (∀ X : E, NormalAt T X) ∧
    ∃ ker : ∀ X, i.essImage X ↔ kernel E T X,
      letI := kernelAction i T ker
      letI := kernelLinear i T ker
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L := by
  let := b.evalAction
  let := lin
  intro ext h
  have gen : IsDominant (action E T) := by
    intro Y
    obtain ⟨X,p,ep⟩ := h.1 Y
    exact ⟨X,_,𝟙 _,p,inferInstance,ep⟩
  have n := normal_iff_largest.mp h.2.1
  have r := ext.restrict
  let := rightAction T
  let := additive T
  let := linear T
  let := (quotient_exact T f K p b lin).2
  let := RestrictAction.action F W
  let := RestrictAction.linear_of_endofunctors F
  have ker : ∀ X, i.essImage X ↔ kernel E T X := h.2.2
  refine ⟨(dominant_iff F (restriction T)).mp gen,n,ker,?_⟩
  let := kernelAction i T ker
  let := kernelLinear i T ker
  have a : TransitiveAction D L := by
    intro x hx y
    obtain ⟨X,z,g,v,mg,ev⟩ := tr x hx y
    let := RestrictAction.action i W
    let := kernelSlice i T ker
    let := slice_full T
    let := slice_faithful T
    let e := (slice T).preimageIso ((r X x).some.symm ≪≫ μₗIso (slice T) X x)
    exact ⟨X,z,g ≫ e.hom,v,inferInstance,ev⟩
  exact ⟨ModuleWeight.exact k a,a.indecomposable k⟩

end CatLib.RelativeSequence.ExteriorRight
