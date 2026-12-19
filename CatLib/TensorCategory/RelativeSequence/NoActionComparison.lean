/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:29:20 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularCounterexample

/-! # Incompatibility of the literal final action with scalar kernels -/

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
open ExteriorRight
attribute [local instance] regularLinearModuleCategory
variable {k : Type v} [Field k] [IsAlgClosed k] {A C : Type (v+1)} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} W]
    [FusionCategory k A] [FusionCategory k C]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    {T : DeligneTensorProduct.{v,v+1} k C A W}
    (X : Extension A T)


variable {M D P Q Y : Type (v+1)}
    [Category.{v} M] [Category.{v} D] [Category.{v} P] [Category.{v} Q] [Category.{v} Y]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [FusionCategory k D] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    [MonoidalLeftAction D M] [LinearModuleCategory D M k]
    [Abelian Q] [Linear k Q] [FiniteAbelianCategory k Q]
    [Abelian Y] [Linear k Y]
    (S : DeligneTensorProduct.{v,v+1} k M D P)
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (U : DeligneTensorProduct.{v,v+1} k C P Q) (V : DeligneTensorProduct.{v,v+1} k C M Y)
    (G : Q ⥤ Y) [G.Additive]
    (act : ∀ (c : C) (m : M) (d : D),
      Nonempty (G.obj (U.tensor.obj.obj (c,S.tensor.obj.obj (m,d))) ≅
        V.tensor.obj.obj (c,d ⊙ₗ m)))

set_option quotPrecheck false
local notation "E" => DualModuleCategory Cᴹᵒᵖ W k
local notation "J" => (rightExactModuleFunctor A A X.middle k).ι
local notation "K" => kernelFunctor X.inclusion X.quotient

include ss act in
/-- No choices of the intervening equivalences in 3.6(iii) make the
ordinary action agree with the scalar-kernel comparison. Here M and
D may be any models of the opposite module and the acting dual. -/
theorem Distinguishes.no_action_iso (w : Distinguishes X) :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient W
    letI := RestrictAction.linear_of_endofunctors X.quotient
    letI := RestrictAction.action X.inclusion X.middle
    letI := RestrictAction.action X.quotient (E)
    letI := RestrictAction.action X.inclusion (E)
    ∀ (e : ModuleFunctor A A (E) ≌ Q) (d : Y ≌ RightExactLinearFunctor k A C),
    ¬ Nonempty (forward X.inclusion T X.marking ≅
      (J) ⋙ (K).postcompose A ⋙ e.functor ⋙ G ⋙ d.functor) := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient W
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := RestrictAction.action X.inclusion X.middle
  let := RestrictAction.linearOfTensorFunctor X.inclusion X.middle k
  let := RestrictAction.action X.quotient (E)
  let := RestrictAction.action X.inclusion (E)
  obtain ⟨_,_,_,_,f,_,nf,_⟩ := w
  rintro e d ⟨v⟩
  let := exterior_action_faithful S ss U V G act
  let H := (K).postcompose A ⋙ e.functor ⋙ G ⋙ d.functor
  let : ((J) ⋙ H).IsEquivalence := (Functor.isEquivalence_iff_of_iso v).mp f
  let R := RightExactModuleFunctor.regularEquivalence k A X.middle
  let L := ModuleFunctor.regularEquivalence A X.middle
  let : ((J) ⋙ L.functor).IsEquivalence := R.isEquivalence_functor
  let := Functor.isEquivalence_of_comp_right (J) L.functor
  exact post_not_equivalence (K) nf e (G ⋙ d.functor)
    (Functor.isEquivalence_of_comp_left (J) H)


include ss act in
/-- In 3.6(ii), allow arbitrary presentations of both relative products.
The first square is the restriction of the first arrow to the unit slice. -/
theorem Distinguishes.no_action_induction (w : Distinguishes X) :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient W
    letI := RestrictAction.linear_of_endofunctors X.quotient
    letI := RestrictAction.right X.inclusion X.middle
    ∀ {R Z : Type (v+1)} [Category.{v} R] [Abelian R] [Linear k R]
      [FiniteAbelianCategory k R] [Category.{v} Z]
      (H : RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := X.middle) (N := A) (P := R) k)
      (I : X.middle ≌ R) (J' : (E) ≌ Z) (L : R ⥤ Z)
      (_ : I.functor ⋙ L ≅ X.quotient ⋙ J'.functor) (e : Z ≌ Q) (d : Y ≌ W),
    ¬ Nonempty ((H.lift (pairing X.inclusion T X.marking)).obj ≅
      L ⋙ e.functor ⋙ G ⋙ d.functor) := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient W
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := RestrictAction.right X.inclusion X.middle
  obtain ⟨_,_,_,_,_,f,nf,_⟩ := w
  rintro R Z _ _ _ _ _ H I J' L u e d ⟨v⟩
  let := exterior_action_faithful S ss U V G act
  exact regular_not_equivalence X.quotient nf I J' L u e (G ⋙ d.functor)
    ((Functor.isEquivalence_iff_of_iso v).mp (f R H))

end CatLib.RelativeSequence.ActionObstruction
