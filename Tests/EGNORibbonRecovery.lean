/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:56:02 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRecovery

noncomputable section
open CatLib CategoryTheory

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
  (q : QuasitriangularStructure k H)

example (r : q.RibbonElement) (X : FiniteModuleRep k H) :
    letI := FiniteModuleRep.braidedCategory q
    letI := FiniteModuleRep.rigidCategory q.antipode_bijective
    (r.toRibbonStructure.θ.hom.app X).hom.hom = X.ρ r.v.inv :=
  r.toRibbonStructure_hom_app X

example (r : q.RibbonElement) : q.ofIsRibbonElement r.isRibbonElement = r :=
  q.ribbonEquiv.left_inv r

example (r : q.RibbonElement) : Coalgebra.counit (R := k) r.v.val = 1 :=
  r.isRibbonElement.counit_eq

example [FiniteDimensional k H] : q.RibbonElement ≃ q.RepRibbon := q.ribbonElementEquiv

#print axioms QuasitriangularStructure.RibbonElement.ofLaws
#print axioms QuasitriangularStructure.RibbonElement.toRibbonStructure
#print axioms QuasitriangularStructure.ribbonElementEquiv
