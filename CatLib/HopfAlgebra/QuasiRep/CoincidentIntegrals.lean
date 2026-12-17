/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:18:19 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.IntegralCharacter

/-! # When do the two integral spaces coincide? (EGNO 6.5.7–9) -/

@[expose] public section
namespace CatLib

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (ε : H →ₐ[k] k) (hl : Module.finrank k (leftIntegrals ε) = 1)

/-- If one left integral survives the augmentation, applying ε to its character
identity shows that the character must be the augmentation itself. -/
theorem integralCharacter_eq_of_counit_ne_zero {t : H} (ht : t ∈ leftIntegrals ε)
    (hne : ε t ≠ 0) : integralCharacter ε hl = ε := by
  ext x
  apply mul_right_cancel₀ hne
  have h := congrArg ε (mul_eq_integralCharacter_smul ε hl t ht x)
  rw [map_mul, map_smul, smul_eq_mul, mul_comm (ε t)] at h
  exact h.symm

/-- For two integral lines, equality is equivalent to the triviality of the
right action on left integrals in the sense of the augmentation. -/
theorem hasCoincidentIntegrals_iff [Module.Finite k H]
    (hr : Module.finrank k (rightIntegrals ε) = 1) :
    HasCoincidentIntegrals ε ↔ integralCharacter ε hl = ε := by
  constructor
  · intro eq
    obtain ⟨t, nt, _⟩ := finrank_eq_one_iff'.mp hl
    have nz : (t : H) ≠ 0 := fun z => nt (Subtype.ext z)
    apply (integralCharacter_eq_iff ε hl t.property nz ε).mpr
    exact show (t : H) ∈ rightIntegrals ε from
      (show leftIntegrals ε = rightIntegrals ε from eq) ▸ t.property
  · intro ha
    apply Submodule.eq_of_le_of_finrank_eq _ (hl.trans hr.symm)
    intro t ht x
    rw [mul_eq_integralCharacter_smul ε hl t ht x, ha]

end CatLib
