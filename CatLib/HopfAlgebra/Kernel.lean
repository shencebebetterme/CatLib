/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:25:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Transport
public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # The kernel of a surjective Hopf algebra morphism

Right exactness of tensor products identifies the kernel on the two
tensor factors with the sum of the two images involving the ideal.
-/

@[expose] public section
namespace CatLib
open Coalgebra HopfAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [HopfAlgebra k A] [HopfAlgebra k B]

/-- In particular a set of algebra relations generates a Hopf ideal
whenever it presents the target of a surjective Hopf algebra map. -/
theorem isHopfIdeal_ker_of_surjective (f : A →ₐc[k] B) (hf : Function.Surjective f) :
    Ideal.IsHopfIdeal k (TwoSidedIdeal.ker f).asIdeal := by
  refine { toIsCoideal := ?_, antipode_mem := ?_ }
  · rw [Submodule.isCoideal_iff_comul_mem]
    have ker : (TwoSidedIdeal.ker f).asIdeal.restrictScalars k = LinearMap.ker f.toLinearMap := by
      ext x
      exact TwoSidedIdeal.mem_ker f
    rw [ker]
    constructor
    · intro x hx
      change f x = 0 at hx
      rw [← CoalgHomClass.counit_comp_apply f x, hx, map_zero]
    · intro x hx
      change f x = 0 at hx
      rw [← TensorProduct.map_ker f.toLinearMap.exact_subtype_ker_map hf
        f.toLinearMap.exact_subtype_ker_map hf, LinearMap.mem_ker]
      exact (CoalgHomClass.map_comp_comul_apply f x).trans (by rw [hx, map_zero])
  · intro x hx
    have h := (TwoSidedIdeal.mem_ker f).mp hx
    apply (TwoSidedIdeal.mem_ker f).mpr
    rw [← antipode_bialgHom, h, map_zero]

end CatLib
