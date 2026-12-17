/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:16:54 +08:00
-/
import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Quarter

noncomputable section
open CategoryTheory MonoidalCategory CatLib QuarterCover

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

example : PivotalFusionCategory ℂ (Cover C) :=
  PivotalFusionCategory.ofPivotal ℂ (pivotal C)

example : quarterTurn C ⊗ quarterTurn C ≅ sign C := quarterTurnSquare C

example (h : ¬ AdmitsSphericalStructure C) : ¬ AdmitsSphericalStructure (Cover C) :=
  fun s => h (spherical_iff.mp s)

#print axioms QuarterCover.quarterTurnSquare
#print axioms QuarterCover.spherical_iff
#print axioms QuarterCover.simpleEquiv
#print axioms LinWangZheng.theorem_3_1
#print axioms LinWangZheng.nonspherical_of_nonpivotal
