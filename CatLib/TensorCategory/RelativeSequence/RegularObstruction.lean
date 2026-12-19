/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:22:32 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.UnitObstruction
public import CatLib.TensorCategory.Module.Conjugation

/-! # Regular sources in the printed comparison functors -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ActionObstruction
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
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
variable {A U V P Z : Type*} [Category* A] [MonoidalCategory A] [Category* U] [Category* V]
    [Category* P] [Category* Z] [MonoidalLeftAction A U] [MonoidalLeftAction A V]

/-- On a regular source, evaluation at the unit identifies
postcomposition by F with F itself. -/
theorem post_full (F : ModuleFunctor A U V) [(F.postcompose A).Full] :
    F.toFunctor.Full := by
  let e := ModuleFunctor.regularEquivalence A U
  let d := ModuleFunctor.regularEquivalence A V
  let t : e.inverse ⋙ F.postcompose A ⋙ d.functor ≅ F.toFunctor :=
    Functor.isoWhiskerRight e.counitIso F.toFunctor ≪≫ Functor.leftUnitor _
  exact Functor.Full.of_iso t

/-- No faithful last arrow can turn the postcomposition in 3.6(iii)
into an equivalence for a non-full F. -/
theorem post_not_equivalence (F : ModuleFunctor A U V) (nf : ¬ F.toFunctor.Full)
    (e : ModuleFunctor A A V ≌ P) (G : P ⥤ Z) [G.Faithful] :
    ¬ (F.postcompose A ⋙ e.functor ⋙ G).IsEquivalence := by
  intro h
  let : (F.postcompose A).Full :=
    Functor.Full.of_comp_faithful_iso (Iso.refl (F.postcompose A ⋙ e.functor ⋙ G))
  exact nf (post_full F)

/-- The same obstruction in 3.6(ii). For the regular second factor,
one can test the first arrow just on pairs (X,1). -/
theorem regular_not_equivalence {U' V' : Type*} [Category* U'] [Category* V']
    (F : U ⥤ V) (nf : ¬ F.Full) (I : U ≌ U') (J : V ≌ V')
    (L : U' ⥤ V') (w : I.functor ⋙ L ≅ F ⋙ J.functor)
    (e : V' ≌ P) (G : P ⥤ Z) [G.Faithful] :
    ¬ (L ⋙ e.functor ⋙ G).IsEquivalence := by
  intro h
  let : L.Full := Functor.Full.of_comp_faithful_iso (Iso.refl (L ⋙ e.functor ⋙ G))
  exact nf (Functor.Full.of_comp_faithful_iso w.symm)

end CatLib.RelativeSequence.ActionObstruction
