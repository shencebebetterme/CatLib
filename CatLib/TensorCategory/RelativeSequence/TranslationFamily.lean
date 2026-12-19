/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:43:02 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationTransport

/-! # Joint naturality of translations in the two Deligne factors -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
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
variable {k : Type l} [Field k] {Q L U E R : Type*}
    [Category.{v} Q] [Category.{v} L] [Category.{v} U] [Category.{v} E] [Category* R]
    [Abelian L] [Linear k L] [Abelian U] [Linear k U] [FiniteTensorCategory k Q]
    [MonoidalCategory E] [MonoidalLeftAction E R]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)

def translationFamily (P : Q ⥤ ModuleFunctor E R R) (I : L ⥤ R) : Q × L ⥤ R :=
  Functor.uncurry.obj (P ⋙ ModuleFunctor.forget ⋙ (Functor.whiskeringLeft L R R).obj I)

/-- The comparison on the generating slice is natural in both variables. -/
def JointTranslations (E : Type*) [Category.{v} E] [MonoidalCategory E] [MonoidalLeftAction E U]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U) : Prop :=
  ∃ P : Q ⥤ ModuleFunctor E U U, Nonempty P.Monoidal ∧
    Nonempty (translationFamily P (slice S) ≅ S.tensor.obj)

theorem JointTranslations.weak [MonoidalLeftAction E U] (h : JointTranslations E S) :
    Translations E S := by
  obtain ⟨P,a,⟨u⟩⟩ := h
  refine ⟨P,a,fun x => ⟨?_ ≪≫ Functor.isoWhiskerLeft (Prod.sectL Q x) u⟩⟩
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro X Y f
  change (P.map f).hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫
    (P.map f).hom.app _ ≫ (P.obj Y).toFunctor.map ((slice S).map (𝟙 x))
  rw [(slice S).map_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

theorem JointTranslations.along (e : U ≌ R)
    (P : Q ⥤ ModuleFunctor E R R) [P.Monoidal]
    (u : translationFamily P (slice S ⋙ e.functor) ≅ S.tensor.obj ⋙ e.functor) :
    letI := LinearAction.along E e
    JointTranslations E S := by
  let := LinearAction.along E e
  let T : ModuleEquivalence E U R :=
    { toFunctor := e.functor, linear := LinearAction.alongLinear E e }
  let W := ModuleFunctor.congr T T
  let : W.functor.Monoidal := ModuleFunctor.conjugationMonoidal T
  let : W.inverse.Monoidal := W.inverseMonoidal
  let F := P ⋙ W.inverse
  refine ⟨F,⟨inferInstanceAs (P ⋙ W.inverse).Monoidal⟩,⟨?_ ≪≫
    Functor.isoWhiskerRight u T.toFunctor.asEquivalence.inverse ≪≫
    Functor.isoWhiskerLeft S.tensor.obj T.toFunctor.asEquivalence.unitIso.symm⟩⟩
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
  simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
  exact (T.toFunctor.asEquivalence.inverse.map_comp
    ((P.map f).hom.app (e.functor.obj ((slice S).obj m)))
    ((P.obj Y).toFunctor.map (e.functor.map ((slice S).map g)))).symm


def translationFamilyIso (P : Q ⥤ ModuleFunctor E R R) {I J : L ⥤ R} (a : I ≅ J) :
    translationFamily P I ≅ translationFamily P J := by
  refine NatIso.ofComponents (fun p => (P.obj p.1).toFunctor.mapIso (a.app p.2)) ?_
  rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
  change ((P.map f).hom.app _ ≫ (P.obj Y).toFunctor.map (I.map g)) ≫
      (P.obj Y).toFunctor.map (a.hom.app n) =
    (P.obj X).toFunctor.map (a.hom.app m) ≫ (P.map f).hom.app _ ≫ (P.obj Y).toFunctor.map (J.map g)
  rw [Category.assoc,← CategoryTheory.Functor.map_comp,a.hom.naturality,
    CategoryTheory.Functor.map_comp,← Category.assoc,← (P.map f).hom.naturality,Category.assoc]

end CatLib.RelativeSequence
