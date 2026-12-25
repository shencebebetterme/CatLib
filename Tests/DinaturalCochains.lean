/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:01:13 +08:00
-/
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main

/-! # The full product coend and the comparison on each tuple -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open DavydovYetter.Bar.Inputs
universe u v w
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D]
  [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
  [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)

example (V : D) (n : ℕ) :
    IsColimit (cowedge (inclusion p n V) (inclusion_dinatural p n V)) :=
  DavydovYetter.Bar.Inputs.isColimit p n V

example (V Q : D) (f g : (p (p V).obj).obj ⟶ Q)
    (h : ∀ X Y, joint p V X Y ≫ f = joint p V X Y ≫ g) : f = g :=
  joint_ext p h

variable (k : Type*) [CommRing k] [Preadditive D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] (A B : RelativeCenter F)

example (n : ℕ) (f : MonadBar.term p.adjunction.toMonad A.1 n ⟶ B.1)
    (x : Multilinear.Word C n) :
    ((reducedIso k p A B).hom.f n (ULift.up f)).val x = inclusion p n A.1 x ≫ f :=
  reducedIso_apply k p A B n f x

#print axioms DavydovYetter.Bar.Inputs.Tuple
#print axioms DavydovYetter.Bar.Inputs.functor
#print axioms DavydovYetter.Bar.Inputs.natural_iff
#print axioms DavydovYetter.Bar.Inputs.dinatural_iff
#print axioms DavydovYetter.Bar.Inputs.bendEquiv
#print axioms DavydovYetter.Bar.Inputs.inclusion_dinatural
#print axioms DavydovYetter.Bar.Inputs.isColimit
#print axioms DavydovYetter.Bar.Inputs.inclusion_comp
#print axioms DavydovYetter.Bar.Inputs.inclusion_succ
#print axioms DavydovYetter.Bar.Inputs.injection
#print axioms DavydovYetter.Bar.Inputs.unit_formula
#print axioms DavydovYetter.Bar.Inputs.injection_action
#print axioms DavydovYetter.Bar.Inputs.crossing_injection
#print axioms DavydovYetter.Bar.Inputs.injection_ext
#print axioms DavydovYetter.Bar.Inputs.joint_ext
#print axioms DavydovYetter.Bar.Inputs.joint_mul
#print axioms DavydovYetter.Bar.Inputs.unique_multiplication
#print axioms DavydovYetter.Bar.Inputs.counit_formula
#print axioms DavydovYetter.Bar.Inputs.comultiplication_formula
#print axioms DavydovYetter.Bar.Inputs.unique_counit
#print axioms DavydovYetter.Bar.Inputs.unique_comultiplication
#print axioms DavydovYetter.Bar.Inputs.unique_action
#print axioms DavydovYetter.Bar.Inputs.unique_crossing
#print axioms DavydovYetter.Bar.Inputs.inverse_crossing
#print axioms DavydovYetter.Bar.Inputs.evaluate_reduceCochain
#print axioms DavydovYetter.Bar.Inputs.separate_mate
#print axioms DavydovYetter.Bar.Inputs.last_mate
#print axioms DavydovYetter.Bar.Inputs.bend_prepend
#print axioms DavydovYetter.Bar.Inputs.bend_boundary
#print axioms DavydovYetter.Bar.Inputs.dinatD_formula
#print axioms DavydovYetter.Bar.Inputs.dinatIso
#print axioms DavydovYetter.Bar.Inputs.dinatIso_apply
#print axioms DavydovYetter.Bar.Inputs.restrict_d_apply
#print axioms DavydovYetter.Bar.Inputs.reducedIso
#print axioms DavydovYetter.Bar.Inputs.reducedIso_apply
