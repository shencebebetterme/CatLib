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

example [FiniteDimensional k H] : q.RibbonElement ≃ q.RepRibbon := q.ribbonElementEquiv

#print axioms QuasitriangularStructure.RibbonElement.toRibbonStructure
#print axioms QuasitriangularStructure.ribbonElementEquiv
