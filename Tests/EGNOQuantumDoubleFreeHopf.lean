/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:26:35 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.FreeHopf

open CatLib.OrderedPresentation Coalgebra HopfAlgebra
open scoped TensorProduct

universe u v
variable {k A B : Type u} [CommRing k] [Ring A] [HopfAlgebra k A]
    [Ring B] [HopfAlgebra k B] {E : Type v} [Semiring E] [HopfAlgebra k E]

#check freeBialgebra
#check freeHopfAlgebra
#check inlBialgHom
#check inrBialgHom
#check freeLiftBialgHom
#check antipode_freeLift

noncomputable example : HopfAlgebra k (free k A B) := inferInstance

example (f : A →ₐc[k] E) (g : B →ₐc[k] E) :
    (freeLiftBialgHom f g).toAlgHom = freeLift f.toAlgHom g.toAlgHom := rfl

example (f : A →ₐc[k] E) (g : B →ₐc[k] E) (a : A) :
    freeLiftBialgHom f g (inl k A B a) = f a := by
  rw [freeLiftBialgHom_apply, freeLift_inl]
  rfl

example (f : A →ₐc[k] E) (g : B →ₐc[k] E) (b : B) :
    freeLiftBialgHom f g (inr k A B b) = g b := by
  rw [freeLiftBialgHom_apply, freeLift_inr]
  rfl

example (f : A →ₐc[k] E) (g : B →ₐc[k] E) (x : free k A B) :
    antipode k (freeLift f.toAlgHom g.toAlgHom x) =
      freeLift f.toAlgHom g.toAlgHom (antipode k x) :=
  antipode_freeLift f g x

#print axioms CatLib.OrderedPresentation.freeBialgebra
#print axioms CatLib.OrderedPresentation.freeHopfAlgebra
#print axioms CatLib.OrderedPresentation.freeLiftBialgHom
#print axioms CatLib.OrderedPresentation.antipode_freeLift
