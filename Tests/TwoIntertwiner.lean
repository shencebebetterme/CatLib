/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:25:00 +08:00
-/
import CatLib.TwoCategory.Morita.IntertwinerEvaluation

/-! Client tests for pseudonatural maps of weak actions. -/
open CategoryTheory Bicategory Pseudofunctor StrongTrans
open CatLib CatLib.TwoCategory CatLib.TwoCategory.Morita Actions
open MonoidalOpposite
attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction
noncomputable section
universe w v u t d e
variable {k : Type w} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {C : Type e} [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    {P Q : Actions.{w,v,u,t,d,e} k C A}

example (η : P ⟶ Q) :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    BimoduleFunctor C A P.base Q.base := intertwiner η

example (η : P ⟶ Q) (a : A) (m : P.base) :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    Functor.LaxLeftLinear.μₗ (intertwiner η).toFunctor (mop a) m =
      (η.naturality a).inv.hom.hom.app m := rfl

example (η : P ⟶ Q) :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    rightExactLinear k P.base Q.base (intertwiner η).toFunctor :=
  (η.app (MonoidalSingleObj.star A)).property

example (P Q : Actions.{w,v,u,t,d,e} k C A) :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    (intertwiners P Q).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

#print axioms Actions.intertwiner
#print axioms Actions.intertwiners
#print axioms Actions.intertwiners_full
#print axioms Actions.intertwiners_faithful

section
variable (B : Type u) [Category.{v} B] [MultifusionCategory k B] [IsAlgClosed k] [CharZero k]
    {F H : ModCat.{v,u} k B ⥤ᵖ ModCat.{d,t} k C}

example (η θ : F ⟶ H) :
    letI := (imageAction k B F).rightAction
    letI := (imageAction k B H).rightAction
    letI := (imageAction k B F).bimodule
    letI := (imageAction k B H).bimodule
    (η ⟶ θ) ≃ ((bimoduleEvaluation k B F H).obj η ⟶ (bimoduleEvaluation k B F H).obj θ) :=
  bimoduleModificationEquiv k B η θ

#print axioms bimoduleEvaluation_rightExact
#print axioms bimoduleEvaluationFullyFaithful
#print axioms bimoduleModificationEquiv
#print axioms bimoduleModificationEquiv_apply
end
