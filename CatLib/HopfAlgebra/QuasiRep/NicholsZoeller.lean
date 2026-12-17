/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:06:54 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Freeness
public import CatLib.HopfAlgebra.QuasiRep.Hopf

/-! # The Nichols–Zoeller theorem for Hopf algebras (EGNO 6.2.6)

The ordinary case follows by taking both associators trivial. Compatibility
with the antipodes need not be supplied as a separate hypothesis.
-/

@[expose] public section
namespace CatLib

universe u v w
variable (k : Type u) [Field k] {B : Type v} {H : Type w} [Ring B] [Ring H]

/-- A bialgebra embedding strictly preserves both trivial associators. -/
def QuasiBialgebra.Embedding.ofBialgHom [Bialgebra k B] [Bialgebra k H]
    (f : B →ₐc[k] H) (hf : Function.Injective f) :
    (QuasiBialgebra.ofBialgebra k B).Embedding (QuasiBialgebra.ofBialgebra k H) where
  toAlgHom := f.toAlgHom
  injective := hf
  counit := fun b => CoalgHomClass.counit_comp_apply f b
  delta := fun b => CoalgHomClass.map_comp_comul_apply f b
  associator := map_one _

variable [IsAlgClosed k] [HopfAlgebra k B] [HopfAlgebra k H] [FiniteDimensional k H]
    (f : B →ₐc[k] H) (hf : Function.Injective f)

include hf in
/-- A finite-dimensional Hopf algebra is free over any Hopf subalgebra. -/
theorem free_of_injective_bialgHom :
    letI := Module.compHom H f.toAlgHom.toRingHom
    Module.Free B H := by
  let : FiniteDimensional k B := FiniteDimensional.of_injective f.toAlgHom.toLinearMap hf
  exact (QuasiBialgebra.Embedding.ofBialgHom k f hf).free
    (QuasiBialgebra.ofBialgebra_isQuasiHopf k B) (QuasiBialgebra.ofBialgebra_isQuasiHopf k H)

include hf in
/-- The dimension of a Hopf subalgebra divides that of the ambient Hopf algebra. -/
theorem finrank_dvd_of_injective_bialgHom :
    Module.finrank k B ∣ Module.finrank k H := by
  let : FiniteDimensional k B := FiniteDimensional.of_injective f.toAlgHom.toLinearMap hf
  exact (QuasiBialgebra.Embedding.ofBialgHom k f hf).finrank_dvd
    (QuasiBialgebra.ofBialgebra_isQuasiHopf k B) (QuasiBialgebra.ofBialgebra_isQuasiHopf k H)

end CatLib
