/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:21:01 +08:00
-/
import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Section
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.Ising.Fusion
import CatLib.Models.FiniteGroupRepresentations.Fusion
import CatLib.Models.RepS3.Category
import CatLib.Models.SuperVectorSpaces

/-! Connectivity is simplicity of the actual unit 1-cell in the hom
category. The examples below include both integral and nonintegral
fusion categories. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory TwoVect

namespace TwoConnectedAlgebraTests
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

example (A : AlgebraObject k) [RigidCategory A.toMonoidal.base.carrier] :
    Simple A.algebra.unit ↔ IsFusionCategory k A.toMonoidal.base.carrier :=
  A.connected_iff_fusion

example (A : AlgebraObject k) :
    A.toMonoidal.AdmitsFusion ↔
      Nonempty (RigidCategory A.toMonoidal.base.carrier) ∧ A.Connected :=
  A.toMonoidal.admitsFusion_iff.trans (and_congr Iff.rfl A.connected_iff_simpleUnit.symm)

theorem fibonacci : (AlgebraObject.ofMultifusion ℂ Fibonacci.Category).Connected :=
  (AlgebraObject.ofMultifusion_connected_iff ℂ Fibonacci.Category).mpr inferInstance

theorem ising : Simple (AlgebraObject.ofMultifusion ℂ Ising.Category).algebra.unit :=
  (AlgebraObject.ofMultifusion_connected_iff ℂ Ising.Category).mpr inferInstance

theorem reps : (AlgebraObject.ofMultifusion ℂ (FDRep ℂ RepS3.G)).Connected :=
  (AlgebraObject.ofMultifusion_connected_iff ℂ (FDRep ℂ RepS3.G)).mpr inferInstance

theorem super : (AlgebraObject.ofMultifusion ℂ (SVec ℂ)).Connected :=
  (AlgebraObject.ofMultifusion_connected_iff ℂ (SVec ℂ)).mpr inferInstance

end TwoConnectedAlgebraTests

#print axioms AlgebraObject.connected_iff_simpleUnit
#print axioms AlgebraObject.connected_iff_fusion
#print axioms AlgebraObject.Comparison.connected_iff
#print axioms AlgebraObject.ofMultifusion_connected_iff
#print axioms connectedRigidAlgebraClassEquiv
#print axioms regularIdentity_projective
#print axioms AlgebraObject.mulRight_faithful
#print axioms AlgebraObject.rightAdjoint_faithful
#print axioms AlgebraObject.mulCounit_section
#print axioms AlgebraObject.mulCounit_section_of_semisimple
#print axioms TwoConnectedAlgebraTests.fibonacci
#print axioms TwoConnectedAlgebraTests.ising
#print axioms TwoConnectedAlgebraTests.reps
#print axioms TwoConnectedAlgebraTests.super
