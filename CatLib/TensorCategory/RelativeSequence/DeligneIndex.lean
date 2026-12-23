/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:03:10 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.KernelAction
public import CatLib.TensorCategory.RelativeSequence.TargetCriterion

/-! # Relative indices directly from a functor to the Deligne target -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open MonoidalOpposite FiniteTensorCategory
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe v b
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] slice_full slice_faithful
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M : Type*} {B : Type b} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

section
variable [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (h : ∀ X, kernel B T (i.obj X))

/-- Restrict to any tensor subcategory carried into the endofunctor factor. -/
@[instance_reducible] def subAction : MonoidalLeftAction A M := by
  let := RestrictAction.action i N
  exact StableImage.action (show StableImage.Stable A (slice T) from h)

omit [i.Full] [IsAlgClosed k] [FiniteAbelianCategory k N] in
theorem subLinear :
    letI := subAction i T h
    LinearModuleCategory A M k := by
  let := RestrictAction.action i N
  let := RestrictAction.linearOfTensorFunctor i N k
  let : (slice T).Linear k := (T.tensor.property.2 _).2
  let : (slice T).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.tensor.property.2 _).1
  exact StableImage.linear (show StableImage.Stable A (slice T) from h) k

end

variable {D U : Type*} [Category.{v} D] [Category.{v} U]
    [Abelian D] [Linear k D] [Abelian U] [Linear k U] [MonoidalCategory U]
    (G : D ≌ RightExactLinearFunctor k M M)
    (S : DeligneTensorProduct.{v,v+1} k C D U)

omit [FiniteTensorCategory k A] [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full] in
theorem into_slice :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (d : U ≌ DualModuleCategory Cᴹᵒᵖ N k) [d.functor.Monoidal] [d.functor.Linear k],
    (S.tensor.obj ⋙ d.functor ⋙ restriction T ≅ RexExterior.exterior T G) →
    ∀ (F : B ⥤ U) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action (F ⋙ d.functor) N
    (∀ X, ∃ q, Nonempty (S.tensor.obj.obj (𝟙_ C,q) ≅ F.obj (i.obj X))) →
    ∀ X, kernel B T (i.obj X) := by
  let := rightAction T
  let := additive T
  let := linear T
  intro d _ _ w F _ _ _ h X
  exact (slice_iff T G S (d.trans (restriction T).asEquivalence) w _).mpr (h X)

/-- Proposition 2.16 with (5) in the Deligne model. Dominance and the
inclusion A ⊆ Ker(F) suffice for the index object, algebraic integrality
and the gap above one. The A-action is the restriction of F. -/
theorem deligne_index (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (d : U ≌ DualModuleCategory Cᴹᵒᵖ N k) [d.functor.Monoidal] [d.functor.Linear k]
      (w : S.tensor.obj ⋙ d.functor ⋙ restriction T ≅ RexExterior.exterior T G)
      (F : B ⥤ U) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F]
      (h : ∀ X, ∃ q, Nonempty (S.tensor.obj.obj (𝟙_ C,q) ≅ F.obj (i.obj X))),
    letI := RestrictAction.action (F ⋙ d.functor) N
    letI := RestrictAction.linear_of_endofunctors (F ⋙ d.functor)
    letI := subAction i T (into_slice i T G S d w F h)
    letI := subLinear i T (into_slice i T G S d w F h)
    IsExactModuleAction A M → IsIndecomposableModuleCategory k A M → IsDominant F →
    let r := globalFPDim k B / (globalFPDim k A * globalFPDim k C)
    IsIntegral ℤ r ∧ (r = 1 ∨ 2 ≤ r) ∧
      ∃ (E : Type (max b (v+1))) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
        (_ : DualModel k B N E) (Y : E), r = fpDim k Y ∧ ∃ f : 𝟙_ E ⟶ Y, Mono f := by
  let := rightAction T
  let := additive T
  let := linear T
  intro d _ _ w F _ _ _ h
  let := RestrictAction.action (F ⋙ d.functor) N
  let := RestrictAction.linear_of_endofunctors (F ⋙ d.functor)
  have stable := into_slice i T G S d w F h
  let := subAction i T stable
  let := subLinear i T stable
  intro ex ind dom
  have ta := ind.transitive k ex
  let j : letI := RestrictAction.action i N; (slice T).LeftLinear A := by
    let := RestrictAction.action i N
    exact StableImage.inclusion (show StableImage.Stable A (slice T) from stable)
  have tr := (canonical T i (F ⋙ d.functor) j).2
  have t : IsDominant (action B T) :=
    (dominant_iff (F ⋙ d.functor) (restriction T)).mpr ((dominant_iff F d.functor).mpr dom)
  have tb := tr.extends_action.transitive_of_subquotients t ta
  exact ⟨tr.integral_index ta t nz,tr.index_gap ta tb nz,tr.realize_index ta tb nz⟩

end CatLib.RelativeSequence.ExteriorRight
