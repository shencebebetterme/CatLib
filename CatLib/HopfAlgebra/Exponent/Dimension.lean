/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:19:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Cubic
public import CatLib.HopfAlgebra.Exponent.Specialization
public import CatLib.HopfAlgebra.Lifting.EtingofGelaki

/-! # The cubic dimension bound in arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

open IntegralPairing Module
set_option maxHeartbeats 850000
/-- Scalar descent of the convolution period does not require an
identification of the universes of the algebra and its field. -/
theorem cubic_charZero (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [CharZero k] :
    Period k H (finrank k H ^ 3) := by
  let K := AlgebraicClosure k
  have : IsSemisimpleRing (K ⊗[k] H) := isSemisimpleRing_baseChange k K H
  apply period_descend k H K
  rw [period_iff_sweedler, ← Module.finrank_baseChange (R := K)]
  exact sweedler_cubic K _

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H]

/-- A free bialgebra lift suffices for the exponent bound on a special fiber. -/
theorem cubic_lift (R A : Type u) [CommRing R] [IsDomain R] [CharZero R] [Algebra R k]
    [IsLocalHom (algebraMap R k)] [Ring A] [Bialgebra R A] [Module.Free R A] [Module.Finite R A]
    (e : k ⊗[R] A ≃ₐc[k] H) (co : IsCosemisimpleCoalgebra k H) :
    Period k H (finrank k H ^ 3) := by
  let := AntipodeLifting.of_special_fiber R A k e
  let F := FractionRing R
  have tr := (larson_radford k H).mp ⟨inferInstance,co⟩
  rw [trace_antipode_sq_equiv e, trace_antipode_sq_scalar_extension] at tr
  have nz : LinearMap.trace R A (antipode R ^ 2) ≠ 0 := fun hz => tr (by rw [hz,map_zero])
  have sem : IsSemisimpleRing (F ⊗[R] A) := by
    refine ((larson_radford F (F ⊗[R] A)).mpr ?_).1
    rw [trace_antipode_sq_scalar_extension]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr nz
  have g := cubic_charZero F (F ⊗[R] A)
  rw [Module.finrank_baseChange] at g
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  exact period_transport e (period_extend R A k (period_descend R A F g))

/-- Specialization from Witt vectors over a splitting field. -/
theorem cubic_geometric [IsAlgClosed k] (co : IsCosemisimpleCoalgebra k H) :
    Period k H (finrank k H ^ 3) := by
  let p := ringChar k
  let := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k p with hp | hp
  · let := Fact.mk hp
    let R := WittVector p k
    let := wittVector_charZero p k
    let := (WittVector.constantCoeff : R →+* k).toAlgebra
    let : IsLocalHom (algebraMap R k) :=
      ⟨fun a hu => WittVector.isUnit_of_coeff_zero_ne_zero a hu.ne_zero⟩
    obtain ⟨A, _, _, _, _, ⟨e⟩⟩ := hasWittBialgebraLift p co
    exact cubic_lift k H R A e co
  · let : CharP k 0 := hp ▸ (inferInstance : CharP k p)
    let := CharP.charP_to_charZero k
    exact cubic_charZero k H

/-- Etingof–Gelaki Theorem 4.3. -/
theorem cubic (co : IsCosemisimpleCoalgebra k H) : exponent k H ∣ finrank k H ^ 3 := by
  let K := AlgebraicClosure k
  obtain ⟨_,hc⟩ := semisimple_pair_baseChange K co
  have g := cubic_geometric K (K ⊗[k] H) hc
  rw [Module.finrank_baseChange] at g
  exact (period_iff k H (antipode_sq_and_finrank co).1 _).mp (period_descend k H K g)

theorem finite (co : IsCosemisimpleCoalgebra k H) : exponent k H ≠ 0 := by
  have h : finrank k H ≠ 0 := fun e => (antipode_sq_and_finrank co).2 (by simp [e])
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero 3 h) (cubic k H co)

end CatLib.HopfExponent
