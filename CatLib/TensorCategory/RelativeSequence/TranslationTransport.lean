/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:56:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionAlong
public import CatLib.FusionCategory.Finiteness.ModuleComparison
public import CatLib.TensorCategory.RelativeSequence.Translation
public import CatLib.TensorCategory.Module.BimoduleCategory

/-! # Transport of coherent translations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open MonoidalOpposite
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
namespace LinearAction
attribute [local instance] endofunctorMonoidalCategory

/-- The equivalence implementing an action transport is itself linear
for the acting category. -/
@[instance_reducible] def alongLinear (C : Type*) [Category* C] [MonoidalCategory C]
    {U R : Type*} [Category* U] [Category* R] [MonoidalLeftAction C R]
    (e : U ≌ R) : letI := along C e; e.functor.LeftLinear C := by
  let := along C e
  let T := curriedActionMop C R ⋙ conjugate e.symm
  let u : curriedActionMop C R ⋙ conjugate e.symm ≅ curriedActionMop C U := Iso.refl T
  let : u.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 T))
  exact (ofComparison e.symm u).linear

end LinearAction

namespace RelativeSequence
variable {k : Type l} [Field k] {Q L U E R : Type*}
    [Category.{v} Q] [Category.{v} L] [Category.{v} U] [Category.{v} E] [Category* R]
    [Abelian L] [Linear k L] [Abelian U] [Linear k U] [FiniteTensorCategory k Q] [MonoidalCategory E] [MonoidalLeftAction E R]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)

/-- A coherent family of translations can be checked after an equivalence
of module categories, using only its effect on the unit slice. -/
theorem Translations.along (e : U ≌ R)
    (P : Q ⥤ ModuleFunctor E R R) [P.Monoidal]
    (u : ∀ x, Nonempty (P ⋙ ModuleFunctor.forget ⋙
      (evaluation R R).obj (e.functor.obj ((slice S).obj x)) ≅
      Prod.sectL Q x ⋙ S.tensor.obj ⋙ e.functor)) :
    letI := LinearAction.along E e
    Translations E S := by
  let := LinearAction.along E e
  let T : ModuleEquivalence E U R :=
    { toFunctor := e.functor, linear := LinearAction.alongLinear E e }
  let W := ModuleFunctor.congr T T
  let : W.functor.Monoidal := ModuleFunctor.conjugationMonoidal T
  let : W.inverse.Monoidal := W.inverseMonoidal
  let F := P ⋙ W.inverse
  refine ⟨F,⟨inferInstanceAs (P ⋙ W.inverse).Monoidal⟩,fun x => ?_⟩
  let Y := Prod.sectL Q x ⋙ S.tensor.obj
  exact ⟨Functor.isoWhiskerRight (u x).some T.toFunctor.asEquivalence.inverse ≪≫
    Functor.isoWhiskerLeft Y T.toFunctor.asEquivalence.unitIso.symm⟩

attribute [local instance] endofunctorMonoidalCategory

/-- For a rigid source, coherent translations automatically act by
exact functors and realize right multiplication on all exterior pairs. -/
theorem Translations.translate [MonoidalLeftAction E U] (h : Translations E S) (Y : Q) :
    ∃ T : U ⥤ U, T.Additive ∧ PreservesFiniteLimits T ∧ PreservesFiniteColimits T ∧
      (∀ X : E, ∀ u : U, Nonempty (T.obj (X ⊙ₗ u) ≅ X ⊙ₗ T.obj u)) ∧
      ∀ X x, Nonempty (T.obj (S.tensor.obj.obj (X,x)) ≅ S.tensor.obj.obj (X ⊗ Y,x)) := by
  obtain ⟨P,⟨mon⟩,v⟩ := h
  let := actionOfMonoidalFunctorToEndofunctorMop (reversedFunctor (P ⋙ ModuleFunctor.forget))
  let T := (P.obj Y).toFunctor
  have ex : PreservesFiniteLimits T ∧ PreservesFiniteColimits T :=
    actionLeft_exact (M := U) (mop Y)
  let := ex.1
  refine ⟨T,Functor.additive_of_preserves_binary_products _,ex.1,ex.2,
    fun X u => ⟨(Functor.LeftLinear.μₗIso (P.obj Y).toFunctor X u).symm⟩,?_⟩
  intro X x
  let H := ModuleFunctor.forget (C := E) ⋙ (evaluation U U).obj ((slice S).obj x)
  exact ⟨T.mapIso ((v x).some.app X).symm ≪≫
    H.mapIso (Functor.Monoidal.μIso P X Y) ≪≫ (v x).some.app (X ⊗ Y)⟩

end RelativeSequence

end CatLib
