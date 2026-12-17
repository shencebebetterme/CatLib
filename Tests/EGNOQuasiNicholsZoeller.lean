/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:07:41 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.NicholsZoeller

/-! EGNO 6.2.6. Test the subalgebra and ordinary Hopf statements in independent universes. -/

open CatLib

universe u v w
variable {k : Type u} [Field k] {B : Type v} {H : Type w} [Ring B] [Ring H]

section QuasiHopf
variable [Algebra k B] [Algebra k H] {Q : QuasiBialgebra k B} {R : QuasiBialgebra k H}
    (i : Q.Embedding R)

example :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    letI := i.toHom.restrictMonoidal
    IsTensorFunctor k (FiniteModuleRep.restrict k i.toAlgHom) :=
  i.restrict_isTensorFunctor

variable [IsAlgClosed k] [FiniteDimensional k H]

example (hQ : Q.IsQuasiHopf) (hR : R.IsQuasiHopf) :
    letI := Module.compHom H i.toAlgHom.toRingHom
    ∃ n : ℕ, 0 < n ∧ Module.finrank k H = Module.finrank k B * n ∧
      Nonempty (H ≃ₗ[B] (Fin n → B)) :=
  i.exists_free_basis hQ hR

example (hQ : Q.IsQuasiHopf) (hR : R.IsQuasiHopf) :
    letI := Module.compHom H i.toAlgHom.toRingHom
    Module.Free B H :=
  i.free hQ hR

include i in
example (hQ : Q.IsQuasiHopf) (hR : R.IsQuasiHopf) :
    Module.finrank k B ∣ Module.finrank k H :=
  i.finrank_dvd hQ hR

end QuasiHopf

section Hopf
variable [IsAlgClosed k] [HopfAlgebra k B] [HopfAlgebra k H] [FiniteDimensional k H]

example (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    Module.Free B H :=
  free_of_injective_bialgHom k f hf

example (f : B →ₐc[k] H) (hf : Function.Injective f) :
    Module.finrank k B ∣ Module.finrank k H :=
  finrank_dvd_of_injective_bialgHom k f hf

end Hopf

#print axioms CatLib.QuasiBialgebra.Hom.restrictMonoidal
#print axioms CatLib.QuasiBialgebra.Embedding.restrict_isTensorFunctor
#print axioms CatLib.QuasiFiberStructure.exists_regular_vector
#print axioms CatLib.QuasiBialgebra.Embedding.exists_free_basis
#print axioms CatLib.QuasiBialgebra.Embedding.free
#print axioms CatLib.QuasiBialgebra.Embedding.finrank_dvd
#print axioms CatLib.free_of_injective_bialgHom
#print axioms CatLib.finrank_dvd_of_injective_bialgHom
