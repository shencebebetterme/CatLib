/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:06:09 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveRightExact
public import CatLib.TensorCategory.RelativeSequence.DeligneIndex

/-! # Images of projectives under the relative action functor -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open MonoidalOpposite FiniteTensorCategory
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe v b
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open ProjectiveEvaluation
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M : Type*} {B : Type b} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

section
variable [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
/-- Theorem 2.9 and (6), with the projective terms grouped by simple
objects of M. The summand at j is Hom(Pⱼ,−) ⊗ (X ⊙ (𝟙 ⊠ Sⱼ)). -/
theorem Extends.projective_image (e : Extends i T) (ta : TransitiveAction A M)
    (dom : IsDominant (action B T)) :
    IsExactModuleAction B N ∧ ∀ (X : B) [Projective X],
      Projective ((action B T).obj X) ∧ ∀ P : SimpleProjectiveCovers M,
        ∃ a : ∀ j, columns P ((action B T).obj X) j ⟶ (action B T).obj X,
          Nonempty (IsColimit (Cofan.mk _ a)) := by
  have ex := ModuleWeight.exact k (e.transitive_of_subquotients dom ta)
  refine ⟨ex,?_⟩
  intro X p
  let H := (action B T).obj X
  have : PreservesFiniteLimits H.obj := (ExteriorRight.functor_exact (B := B) T).2.2 X
  have proj (j : SimpleClass M) : Projective (H.obj.obj j.rep) := ex X p _
  have s := split_of_isAlgClosed M k
  exact ⟨projective_of_exact (SimpleProjectiveCovers.choose k M) H proj s,
    fun P => coproduct P H proj s⟩
end

namespace ExteriorRight
attribute [local instance] slice_full slice_faithful
variable (i T)
variable {D U : Type*} [Category.{v} D] [Category.{v} U]
    [Abelian D] [Linear k D] [Abelian U] [Linear k U] [MonoidalCategory U]
    (G : D ≌ RightExactLinearFunctor k M M)
    (S : DeligneTensorProduct.{v,v+1} k C D U)

/-- Theorem 2.9 in the Deligne target of (5). -/
theorem deligne_projective :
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
    IsExactModuleAction B N ∧ ∀ (X : B) [Projective X], Projective (F.obj X) := by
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
  obtain ⟨ex,p⟩ := tr.extends_action.projective_image ta t
  refine ⟨ex, fun X _ => ?_⟩
  exact ((d.trans (restriction T).asEquivalence).map_projective_iff (F.obj X)).mp (p X).1

end ExteriorRight
end CatLib.RelativeSequence
