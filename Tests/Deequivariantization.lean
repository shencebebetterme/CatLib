/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:39:19 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.CentralAlgebra
import CatLib.TensorCategory.Deequivariantization.Representation

/-! # Clients for the two comparison functors

These tests check both equivalences on objects. In the forward direction
the carrier is an orbit sum, and in the reverse direction it is the free
module on the original object.
-/

noncomputable section
open CatLib CategoryTheory MonoidalCategory EquivariantObject MonObj

section
variable (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]

example : C ≌ RightModules (regularAlgebra G C).X := recovery G C

example (X : C) : ((recovery G C).functor.obj X).A = (induction G C).obj X := rfl

example (g : G) : μ[(regularAlgebra G C).X].hom ≫ regularEval C g =
    (regularEval C g ⊗ₘ regularEval C g) ≫ (λ_ (𝟙_ C)).hom := regular_mul_eval C g

variable [MonoidalPreadditive C]

example : IsCommMonObj (regularCentral G C) := inferInstance

example : μ[(centralFunctionAlgebra G C).X].f = μ[(regularAlgebra G C).X] := rfl
end

section
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
  {C : Type*} [Category* C] [FusionCategory k C]
  (J : FDRep k G ⥤ Center C) [J.Monoidal] [J.Additive]

example : C ≌ Deequivariantization.Equivariant (J ⋙ Center.forget C) :=
  Deequivariantization.centralRecovery J

example (X : C) :
    letI := Deequivariantization.action (J ⋙ Center.forget C)
    ((Deequivariantization.centralRecovery J).functor.obj X).obj.A =
      X ⊗ (Deequivariantization.algebra (J ⋙ Center.forget C)).X := rfl
end

#print axioms CatLib.EquivariantObject.recovery
#print axioms CatLib.EquivariantObject.regular_mul_eval
#print axioms CatLib.EquivariantObject.centralFunctionAlgebra
#print axioms CatLib.GaloisAlgebra.fullyFaithful
#print axioms CatLib.GaloisAlgebra.descent
#print axioms CatLib.Deequivariantization.centralRecovery
