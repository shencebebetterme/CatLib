/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:32:45 +08:00
-/
import CatLib.Models.RankThree.Realizations
import CatLib.Models.RankTwo.Realizations
import CatLib.Models.GradedVec.TwistedFusion
import CatLib.Models.GradedVec.CyclicThreeFusion
import CatLib.Models.FiniteVectorSpaces.Fusion
import CatLib.Models.RepS3.Fusion

/-! Check that the concrete packages reuse the original tensor products and duals. -/

open CategoryTheory CatLib
noncomputable section

example : FusionCategory ℂ Fibonacci.Category := inferInstance
example : FusionCategory ℂ Ising.Category := inferInstance
example : FusionCategory ℂ RepS3.Orthogonal.Category := inferInstance
example : FusionCategory ℂ EvenE6.Category := inferInstance
example : FusionCategory ℂ EvenSU2Five.Category := inferInstance
example : FusionCategory ℂ CyclicThree.Category := inferInstance

example : (inferInstance : FusionCategory ℂ Fibonacci.Category).rigid =
    Fibonacci.rigidCategory := rfl
example : (inferInstance : FusionCategory ℂ Ising.Category).rigid =
    Ising.rigidCategory := rfl

section Graded

universe u
variable (k G : Type u) [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

example : PointedTensorCategory k (GradedVec k G) := inferInstance
example : PointedTensorCategory k (TwistedGradedVec ω hω) := inferInstance

variable [Finite G]

example : PointedFusionCategory k (GradedVec k G) := inferInstance
example : PointedFusionCategory k (TwistedGradedVec ω hω) := inferInstance
example : (inferInstance : FusionCategory k (GradedVec k G)).monoidal =
    GradedVec.monoidal k G := rfl
example : (inferInstance : FusionCategory k (TwistedGradedVec ω hω)).monoidal =
    TwistedGradedVec.monoidal ω hω := rfl

example : SymmetricFusionCategory k (FGModuleCat.{u} k) := inferInstance
example [NeZero (Nat.card G : k)] : SymmetricFusionCategory k (FDRep k G) := inferInstance

end Graded

section Pointed

variable (k : Type*) [Field k] (C : Type*) [Category* C] [p : PointedFusionCategory k C]

example : p.toPointedTensorCategory.toTensorCategory = p.toFusionCategory.toTensorCategory := rfl

end Pointed
