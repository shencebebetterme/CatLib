import CatLib.HopfAlgebra.QuasiRep.Hopf

/-! An ordinary Hopf algebra has a quasi-antipode before any finiteness assumption. -/
noncomputable section
open CatLib
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

example : QuasiAntipode (QuasiBialgebra.ofBialgebra k H) :=
  QuasiAntipode.ofHopfAlgebra k H

example [FiniteDimensional k H] : (QuasiBialgebra.ofBialgebra k H).IsQuasiHopf :=
  QuasiBialgebra.ofBialgebra_isQuasiHopf k H

#print axioms CatLib.QuasiAntipode.ofHopfAlgebra
#print axioms CatLib.QuasiAntipode.ofHopfAlgebra_bijective
#print axioms CatLib.QuasiBialgebra.ofBialgebra_isQuasiHopf
