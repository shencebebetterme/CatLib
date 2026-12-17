/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:49:07 +08:00
-/
import CatLib.FusionCategory.Grading.PicardClassification

/-! # Clients of the correspondence between bimodule products and graded extensions -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]

section Construction
variable {H B : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
  [Category.{u} B] [FusionCategory k B] {A : TensorReassociation H}
  {D : A.GradedStructure k G} {P : PicardMultiplication k G B}
  (F : P.Presentation D) (N : D.NeutralTensor B) (j : D.Correction)

example (g : G) : InverseBimoduleCategories.{u,u+1} k B B
    (P.piece g).carrier (P.piece g⁻¹).carrier := P.inversePair g

example (g h : G) (Z : H) (hz : D.grade Z = g*h)
    (hs : Function.Bijective (algebraMap k (End Z))) :
    ∃ X Y : H, D.grade X = g ∧ D.grade Y = h ∧ Nonempty (Retract Z (A.tensor X Y)) :=
  F.exists_retract g h Z hz hs

-- Neither cancellation proof uses the choice of a pentagon correction.
example : (A.tensorLeft N.unit).FullyFaithful := (F.extensionData N).cancelLeft

example : (A.tensorRight N.unit).FullyFaithful := (F.extensionData N).cancelRight

example : FusionCategory k (F.pieces N j).Total := inferInstance

example : (F.pieces N j).grading.IsFaithful := (F.pieces N j).faithful

example (g : G) : (P.piece g).carrier ≌ (F.pieces N j).grading.Component g :=
  F.pieceEquivalence N j g

example (g : G) : (F.pieceEquivalence N j g).functor.Linear k := inferInstance

example (g h : G) :
    (P.product g h).tensor.obj.toFunctor ⋙ F.embed N j (g*h) ≅
      ((F.embed N j g).prod (F.embed N j h)) ⋙ tensor (F.pieces N j).Total :=
  F.multiplicationIso N j g h

example {M : Type*} [Category* M] [MonoidalCategory M] [MonoidalLeftAction M H]
    (Q : D.ModulePresentation M) :
    Q.obstruction₄ = 0 ↔ ∃ a, Nonempty (D.FusionRealization a) :=
  F.obstruction₄_eq_zero_iff N Q

end Construction

section Reconstruction
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  (γ : FusionGrading k C G) (hf : γ.IsFaithful)

attribute [local instance] FusionGrading.neutralFusionCategory

example (g : G) : (γ.picardMultiplication hf).classOf g = γ.componentClass hf g :=
  γ.picardMultiplication_classOf hf g

example : (γ.picardSystem hf).grading.GradedEquivalence γ := γ.picardReconstruction hf

example : (γ.picardReconstructionNeutral hf).hom.IsMonoidal := inferInstance

end Reconstruction

open PicardMultiplication
#print axioms unit_of_tensor_unit
#print axioms isMonoidal_of_tensor
#print axioms PicardMultiplication.inversePair
#print axioms PicardMultiplication.classOf_one
#print axioms Presentation.exists_retract
#print axioms SchurGenerators.fullyFaithful_of_idempotent
#print axioms TensorReassociation.GradedStructure.NeutralTensor.cancelLeftOfDominance
#print axioms TensorReassociation.GradedStructure.NeutralTensor.cancelRightOfDominance
#print axioms Presentation.extensionData
#print axioms Presentation.pieceEquivalence
#print axioms Presentation.multiplicationIso
#print axioms Presentation.obstruction₄_eq_zero_iff
#print axioms Presentation.classification
#print axioms FusionGrading.picardPresentation
#print axioms FusionGrading.picardReconstruction
#print axioms FusionGrading.picardReconstructionNeutral
