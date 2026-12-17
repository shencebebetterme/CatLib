/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:27:32 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.HopfGeneric
public import CatLib.HopfAlgebra.IntegralPairingBaseChange

/-! # Number-field forms of semisimple Hopf algebras (EGNO 9.1.8)

The normalized integral used in spreading out need not belong to the
smaller final field. Semisimplicity descends independently by testing a
nonzero integral over the number field itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- For finite-dimensional Hopf algebras, semisimplicity descends along
any extension of fields. -/
theorem semisimple_of_baseChange (E k A : Type*) [Field E] [Field k] [Algebra E k]
    [Ring A] [HopfAlgebra E A] [FiniteDimensional E A] [IsSemisimpleRing (k ⊗[E] A)] :
    IsSemisimpleRing A := by
  obtain ⟨t, ht, nz⟩ := IntegralPairing.exists_leftIntegral E A
  have ne : (1 : k) ⊗ₜ[E] t ≠ 0 := by
    intro eq
    apply nz
    apply Module.Flat.tensorProduct_mk_injective E A k
    exact eq.trans (TensorProduct.tmul_zero _ _).symm
  have h := counit_ne_zero_of_isSemisimpleRing (Bialgebra.counitAlgHom k (k ⊗[E] A))
    (IntegralPairing.leftIntegral_baseChange E k A ht) ne
  apply ((QuasiBialgebra.ofBialgebra_isQuasiHopf E A).semisimple_iff_counit_ne_zero ht nz).mpr
  intro he
  apply h
  change counit (R := E) t • (1 : k) = 0
  change counit (R := E) t = 0 at he
  rw [he, zero_smul]

/-- EGNO Corollary 9.1.8 for semisimple Hopf algebras. A finite-dimensional
semisimple Hopf algebra over an algebraically closed field of characteristic
zero admits a semisimple Hopf form over a number field, and its scalar
extension is Hopf-isomorphic to the original algebra. The isomorphism also
respects the antipode by `CatLib.antipode_bialgEquiv`. -/
theorem exists_numberField_form (k H : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] :
    ∃ E : IntermediateField ℚ k, NumberField E ∧
      ∃ (b : Basis (Fin (finrank k H)) k H) (d : DefinedOver E b),
        letI := d.hopf
        FiniteDimensional E d.algebra ∧ IsSemisimpleRing d.algebra ∧
          Nonempty ((k ⊗[E] d.algebra) ≃ₐc[k] H) := by
  obtain ⟨E, nf, b, d⟩ := exists_numberField_basis (finBasis k H)
  let := d.hopf
  let : FiniteDimensional E d.algebra := Module.Finite.of_basis d.model.source
  obtain ⟨e⟩ := d.baseChange_equiv
  let := e.symm.toAlgEquiv.toRingEquiv.isSemisimpleRing
  exact ⟨E, nf, b, d, inferInstance, semisimple_of_baseChange E k d.algebra, ⟨e⟩⟩

end CatLib.ScalarDescent
