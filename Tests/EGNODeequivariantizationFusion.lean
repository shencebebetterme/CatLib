/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:45:59 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.Fusion

noncomputable section
open CategoryTheory CatLib CatLib.Deequivariantization
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C] [FusionCategory k C]
  (J : FDRep k G ⥤ Center C) [J.Braided] [J.Additive] [J.Linear k]
  [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful]

example : FusionCategory k (Modules (J ⋙ Center.forget C)) := moduleFusion J

example : letI := moduleTensor J; letI := action (J ⋙ Center.forget C); letI := tensorAction J
    ∃ e : C ≌ Equivariant (J ⋙ Center.forget C), Nonempty e.functor.Monoidal :=
  exists_monoidal_recovery J

#print axioms FiniteGroupRepresentations.card_ne_zero_of_constant_split
#print axioms CentralMonObj.rigidOfSeparable
#print axioms CentralMonObj.fusionOfConnected
#print axioms functionAlgebra_connected
#print axioms card_ne_zero_of_fullyFaithful
#print axioms moduleFusion
#print axioms exists_monoidal_recovery
