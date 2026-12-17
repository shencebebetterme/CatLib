/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:35:29 +08:00
-/
import CatLib.HopfAlgebra.Transport

open CatLib HopfAlgebra

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [HopfAlgebra k B]

example [h : Bialgebra k A] (e : A ≃ₐc[k] B) :
    (transportHopfAlgebra e).toBialgebra = h := rfl

example [Bialgebra k A] (e : A ≃ₐc[k] B) (a : A) :
    letI := transportHopfAlgebra e
    antipode k (e a) = e (antipode k a) := by
  let := transportHopfAlgebra e
  exact antipode_bialgEquiv e a

#check transportHopfAlgebra
#check antipode_bialgHom
#check antipode_bialgEquiv
#print axioms transportHopfAlgebra
#print axioms transportHopfAlgebra_antipode
#print axioms antipode_bialgHom
#print axioms antipode_bialgEquiv
