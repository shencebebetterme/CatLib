/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:38:10 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.QuotientFunctor

/-! # Exact quotients with their monoidal evaluation comparison -/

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
open DualModuleCategory

variable [IsAlgClosed k] [FiniteAbelianCategory k L] [FiniteAbelianCategory k W]
    {D : Type*} [Category.{v} D] [FiniteTensorCategory k D]
    (i : D ⥤ E) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]

/-- A quotient tensor functor with the given evaluation action. The conditions
on the kernel category use the action obtained from the quotient itself. -/
def FunctorPresentation : Prop :=
  letI := rightAction T
  letI := additive T
  letI := linear T
  letI := b.monoidal
  ∃ (G : E ⥤ DualModuleCategory Qᴹᵒᵖ W k) (_ : G.Monoidal) (_ : G.Linear k)
    (_ : PreservesFiniteLimits G) (_ : PreservesFiniteColimits G)
    (z : G ⋙ toEnd k Qᴹᵒᵖ W ≅ b.equiv.functor ⋙ toEnd k B W),
    z.hom.IsMonoidal ∧ IsDominant G ∧
    letI := RestrictAction.action G W
    letI := RestrictAction.linear_of_endofunctors G
    (∀ X : E, NormalAt T X) ∧
    ∃ ker : ∀ X, i.essImage X ↔ kernel E T X,
      letI := kernelAction i T ker
      letI := kernelLinear i T ker
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L

include p in
theorem presentation [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    (lin : letI := b.evalAction; LinearModuleCategory E W k) (tr : TransitiveAction D L) :
    letI := b.evalAction
    letI := lin
    Extends i T → IsExact i T → FunctorPresentation T b i := by
  let := rightAction T
  let := additive T
  let := linear T
  let := b.monoidal
  let := b.evalAction
  let := lin
  intro ext h
  obtain ⟨dom,n,ker⟩ := quotient_sequence T f K p b i lin tr ext h
  have e := quotient_exact T f K p b lin
  refine ⟨quotient T f K p b,inferInstance,inferInstance,e.1,e.2,
    Iso.refl _,?_,dom,n,ker⟩
  constructor
  · apply Quiver.Hom.unmop_inj
    ext w
    change ((𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ _) ≫ 𝟙 _) = 𝟙 _ ≫ _
    simp
    rfl
  · intro X Y
    apply Quiver.Hom.unmop_inj
    ext w
    change ((𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ _) ≫ 𝟙 _) = _ ≫ _
    simp
    let g := (Functor.LaxMonoidal.μ b.equiv.functor X Y).unmop.hom.hom.app w
    change g = 𝟙 _ ≫ 𝟙 _ ≫ g
    simp

end CatLib.RelativeSequence.ExteriorRight
