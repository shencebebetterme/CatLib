/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:35:46 +08:00
-/
import papers.P20210723_Decoppet_SemisimpleModule2Categories.Main
import papers.P20220513_Decoppet_RigidAndSeparableAlgebras.Main
import papers.P20220818_Decoppet_MoritaTheoryOfFusion2Categories.Main

/-! # Applications from papers 91–93 -/
open CategoryTheory CatLib CatLib.TwoCategory

noncomputable section
universe u v w
section
open Gray.Ordered
variable {P X : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    [PartialOrder X] {R : RightAction P X} (r : Reflection R)

example (x : X) : r.reconstruction x = r.comparison.val x := rfl
example (x : X) (p : P) :
    R.act r.generator p ≤ x ↔ p ≤ (r.reconstruction x).obj := r.represents x p

example : Biequivalence (Alg P) (Gray.Ordered.Mod P) := morita P

example (S T : Alg P) (m : S ⟶ T) :
    (morita P).functor.map m = tensorWith (S := S.alg) (T := T.alg) m := rfl
end

section
open TwoVect
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (A B : AlgebraObject k)

example : AlgebraObject.Map A B ≌ LinearMonoidal.Map A.toMonoidal B.toMonoidal :=
  AlgebraObject.Map.homEquivalence A B

example [RigidCategory A.toMonoidal.base.carrier] :
    A.separableMultiplication.section_ ≫ A.separableMultiplication.counit = 𝟙 _ :=
  A.separableMultiplication.section_counit

example : letI := A.algebra.monoidal
          Biequivalence A.algebra.LeftModules (ModCat.{u,u+1} k A.base.carrier) :=
  A.algebra.moduleBiequivalence
end

section
open Bicategory Pseudofunctor StrongTrans Morita
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type u) [Category.{v} A] [MultifusionCategory k A]
    {B : Type u} [Category.{v} B] [MultifusionCategory k B]
    {F H : ModCat.{v,u} k A ⥤ᵖ ModCat.{v,u} k B}

example (η θ : F ⟶ H) :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    (η ⟶ θ) ≃ ((bimoduleEvaluation k A F H).obj η ⟶ (bimoduleEvaluation k A F H).obj θ) :=
  bimoduleModificationEquiv k A η θ

example [IsBiequivalence F] : A ≌ EndMonoidal (F.obj (ModCat.regular k A)) :=
  tensorEquivalence k A F

end

#print axioms Gray.External.regular
#print axioms Gray.External.Bimodule.multiply
#print axioms Gray.External.LeftAction.orbit
#print axioms Gray.External.Linear.obj_eq_orbit
#print axioms Gray.External.Transformation.id
#print axioms Gray.External.Modification.comp
#print axioms Gray.Ordered.Reflection.represents
#print axioms Gray.Ordered.Reflection.internalEnd
#print axioms Gray.Ordered.Reflection.reconstruction
#print axioms Gray.Ordered.Reflection.ofAlgebra

#print axioms Gray.Algebra.regular
#print axioms Gray.Algebra.id
#print axioms Gray.Algebra.Hom.regular
#print axioms Gray.Ordered.freeAdjunction
#print axioms TwoVect.algebraClassEquiv
#print axioms TwoVect.AlgebraObject.Map.homEquivalence
#print axioms TwoVect.rigidAlgebraClassEquiv
#print axioms TwoVect.connectedRigidAlgebraClassEquiv
#print axioms TwoVect.AlgebraObject.doubleOpposite
#print axioms TwoVect.AlgebraObject.braidingEquiv
#print axioms BimoduleFunctor.adjoint
#print axioms BimoduleFunctor.adjoint_left_triangle
#print axioms BimoduleFunctor.adjoint_right_triangle
#print axioms TwoVect.AlgebraObject.separable_of_bimodule_product
#print axioms ModCat.separableOfDominant
#print axioms TwoVect.Enveloping.ofMultifusionIso
#print axioms TwoVect.AlgebraObject.envelopingIso
#print axioms TwoVect.AlgebraObject.separableMultiplication

#print axioms TwoVect.Algebra.moduleBiequivalence
#print axioms TwoVect.InternalModule.lineator_unique
#print axioms TwoVect.Algebra.regularBimodule
#print axioms TwoVect.RelativeProduct.homEquivalence
#print axioms TwoVect.RelativeProduct.existsUnique_cell
#print axioms TwoVect.InternalBimodule.productRegular
#print axioms Morita.modificationEquiv
#print axioms Morita.evaluationFullyFaithful
#print axioms Morita.Actions.bimodule
#print axioms Morita.tensorEquivalence
#print axioms Morita.generates
#print axioms Morita.bimoduleEvaluationFullyFaithful
#print axioms Morita.bimoduleModificationEquiv
#print axioms Gray.Ordered.relativeIsColimit
#print axioms Gray.Ordered.evaluate_comp
#print axioms Gray.Ordered.wattsBiequivalence
#print axioms Gray.Ordered.wattsEquivariant
#print axioms Gray.Ordered.wattsPseudonat
#print axioms Gray.Ordered.RightAction.modificationUnique
#print axioms Gray.Ordered.morita
#print axioms Gray.Ordered.morita_iff
#print axioms Gray.Ordered.RightAction.doubleCentralizer
