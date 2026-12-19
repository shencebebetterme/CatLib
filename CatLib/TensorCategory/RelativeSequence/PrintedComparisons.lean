/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:28:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularUnitEquivalence
public import CatLib.TensorCategory.RelativeSequence.RegularFirstArrow
public import CatLib.TensorCategory.Module.DualExactAction

/-! # The printed comparison arrows on relative products and module functors -/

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
open RelativeDeligneTensorProduct BalancedBifunctor
variable {k : Type v} [Field k] {A B E U V : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} E] [Category.{v} U] [Category.{v} V]
    [Abelian A] [Linear k A] [MonoidalCategory A] [Abelian B] [Linear k B]
    [Abelian E] [Linear k E] [Abelian U] [Linear k U] [Abelian V] [Linear k V]
    {P Z : Type*} [Category* P] [Category* Z]

section
variable [MonoidalRightAction A B] [MonoidalRightAction A E]
    (S : RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := B) (N := A) (P := U) k)
    (T : RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := E) (N := A) (P := V) k)
    (r : rightExactBilinear k B A B (regularTensor A B).toFunctor)
    (t : rightExactBilinear k E A E (regularTensor A E).toFunctor)
include r t in
/-- Theorem 3.6(ii), with the first arrow specified on the pure tensors
of any two models. An ordinary action in the last step is faithful. -/
theorem tensor_not_equivalence (F : B ⥤ E) (nf : ¬ F.Full) (L : U ⥤ V)
    (w : S.tensor.obj.toFunctor ⋙ L ≅ F.prod (𝟭 A) ⋙ T.tensor.obj.toFunctor)
    (e : V ≌ P) (G : P ⥤ Z) [G.Faithful] :
    ¬ (L ⋙ e.functor ⋙ G).IsEquivalence := by
  let := S.atUnit_equivalence r
  let := T.atUnit_equivalence t
  exact regular_not_equivalence F nf S.tensor.obj.atUnit.asEquivalence
    T.tensor.obj.atUnit.asEquivalence L (S.atUnit_square T F L w) e G

end

section
variable [MonoidalLeftAction A B] [LinearModuleCategory A B k] [MonoidalLeftAction A E]
open RightExactModuleFunctor

/-- The same obstruction after restricting the functor categories in
3.6(iii) to right exact linear module functors. -/
theorem rex_not_equivalence (F : RightExactModuleFunctor A B E k)
    (nf : ¬ F.obj.toFunctor.Full) (e : RightExactModuleFunctor A A E k ≌ P)
    (G : P ⥤ Z) [G.Faithful] :
    ¬ (postcompose A F ⋙ e.functor ⋙ G).IsEquivalence := by
  intro h
  let : (postcompose A F).Full :=
    Functor.Full.of_comp_faithful_iso (Iso.refl (postcompose A F ⋙ e.functor ⋙ G))
  let d := RightExactModuleFunctor.regularEquivalence k A B
  let V := (rightExactModuleFunctor A A E k).ι ⋙ (ModuleFunctor.regularEquivalence A E).functor
  let u : d.inverse ⋙ postcompose A F ⋙ V ≅ F.obj.toFunctor :=
    Functor.isoWhiskerRight d.counitIso F.obj.toFunctor ≪≫ Functor.leftUnitor _
  exact nf (Functor.Full.of_iso u)

end

end CatLib.RelativeSequence.ActionObstruction
