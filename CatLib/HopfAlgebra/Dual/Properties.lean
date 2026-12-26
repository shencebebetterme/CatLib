/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Hopf.Dual.
-/
module
/-
The dual of a finite free bialgebra or Hopf algebra: the dual algebra, and the coproduct,
counit and antipode transposed from the product, unit and antipode.
-/
public import CatLib.HopfAlgebra.Dual

@[expose] public section
/-! # The dual of a finite free Hopf algebra: structure maps -/

open TensorProduct

namespace Hopf

namespace Dual

section Module

variable (R H : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H]

instance instFree [Module.Free R H] [Module.Finite R H] : Module.Free R (Dual R H) :=
  Module.Free.of_equiv (linearEquiv R H).symm

instance instFinite [Module.Free R H] [Module.Finite R H] : Module.Finite R (Dual R H) :=
  Module.Finite.equiv (linearEquiv R H).symm

end Module

end Dual

end Hopf
