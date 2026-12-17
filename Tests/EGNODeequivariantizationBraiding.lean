/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:46:36 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.BraidedFusion

noncomputable section
open CategoryTheory MonoidalCategory CatLib
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (F : FDRep k G ⥤ C) [F.Braided] [F.Additive]
  [F.Linear k] [F.Full] [F.Faithful] (h : ∀ (V : FDRep k G) (X : C), Centralizes X (F.obj V))

example : BraidedFusionCategory k (Deequivariantization.Modules F) :=
  Deequivariantization.braidedFusion F h

#print axioms EquivariantObject.RegularRep.transparent
#print axioms RightModules.braidedOfTransparent
#print axioms RightModules.quotient_braiding_of_transparent
#print axioms RightModules.freeBraidedOfTransparent
#print axioms Deequivariantization.functionAlgebra_connectedEtale
#print axioms Deequivariantization.braidedFusion
