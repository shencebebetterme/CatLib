/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:16:40 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Maschke

/-! # Integral spaces of a semisimple augmented algebra

In the semisimple case the augmentation is injective on the left integral
space. Thus every left integral is a right integral. Multiplication by a
normalized left integral identifies the right integral space with the same
line. This needs neither an antipode nor algebraic closure of the field.
-/

@[expose] public section
namespace CatLib

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [IsSemisimpleRing A]

/-- Any semisimple augmented algebra has coincident integral spaces. -/
theorem hasCoincidentIntegrals_of_isSemisimpleRing (ε : A →ₐ[k] k) :
    HasCoincidentIntegrals ε := by
  apply le_antisymm
  · intro t ht x
    apply sub_eq_zero.mp
    by_contra nz
    have h := (leftIntegrals ε).sub_mem (mul_mem_leftIntegrals ε ht x)
      ((leftIntegrals ε).smul_mem (ε x) ht)
    exact counit_ne_zero_of_isSemisimpleRing ε h nz (by
      rw [map_sub, map_mul, map_smul, smul_eq_mul, mul_comm, sub_self])
  · obtain ⟨L, hL, norm⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing ε
    intro t ht
    have eq : t = ε t • L := by rw [← hL t, ht L, norm, one_smul]
    rw [eq]
    exact (leftIntegrals ε).smul_mem (ε t) hL

end CatLib
