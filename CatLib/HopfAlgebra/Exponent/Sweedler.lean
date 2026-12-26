/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:33:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Drinfeld
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive
public import CatLib.QuantumTopology.RMatrix
public import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.CubeBound
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.Triangular
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Proofs.Cauchy

/-! # Convolution period and the order of the Drinfeld element

The positive-period definition and convolution order give zero in the
infinite case. For an involutive antipode the twist disappears from
each power and the resulting order equals CatLib's Hopf exponent.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open WithConv HopfAlgebra Coalgebra Module
open scoped RingTheory.LinearMap
universe u

section Arbitrary
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- The order of the identity for convolution. -/
def sweedlerExponent : ℕ := orderOf (toConv (LinearMap.id : H →ₗ[k] H))

theorem sweedlerExponent_eq : sweedlerExponent k H = Hopf.exponent k H :=
  Hopf.sInf_convPow_id_eq_orderOf.symm

theorem sweedlerExponent_dvd_iff (n : ℕ) :
    sweedlerExponent k H ∣ n ↔ ∀ x : H,
      HopfIndicator.power k H n x = counit (R := k) x • (1 : H) :=
  orderOf_dvd_iff_pow_eq_one.trans (Hopf.convPow_id_eq_one_iff n)

variable [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The cubic bound without a universe restriction on the algebra. -/
theorem sweedler_cubic [IsAlgClosed k] [CharZero k] :
    sweedlerExponent k H ∣ finrank k H ^ 3 := by
  rw [sweedlerExponent_eq]
  exact (Hopf.exponent_dvd_finrank_cube_of_isSemisimpleRing (k := k) (H := H)).2

/-- A single test at the cube works for every element. -/
theorem power_cube [IsAlgClosed k] [CharZero k] (x : H) :
    HopfIndicator.power k H (finrank k H ^ 3) x = counit (R := k) x • (1 : H) :=
  (sweedlerExponent_dvd_iff k H _).mp (sweedler_cubic k H) x

theorem sweedler_cauchy (A : Type*) [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [IsSemisimpleRing A] {p : ℕ} (hp : p.Prime) :
    p ∣ sweedlerExponent ℂ A ↔ p ∣ finrank ℂ A := by
  rw [sweedlerExponent_eq]
  exact ((Hopf.prime_dvd_finrank_iff_dvd_exponent_proved (H := A)).2 p hp).symm

theorem sweedler_triangular {A : Type*} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [IsSemisimpleRing A] {q : QuasitriangularStructure ℂ A}
    (h : q.IsTriangular) : sweedlerExponent ℂ A ∣ finrank ℂ A := by
  rw [sweedlerExponent_eq]
  exact (Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular_proved
    _ (q.triangular_iff.mp h)).2

end Arbitrary

section Drinfeld
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

theorem exponent_eq_sweedler_of_involutive (h : Function.Involutive (antipode k (A := H))) :
    exponent k H = sweedlerExponent k H := by
  have hd (n : ℕ) : exponent k H ∣ n ↔ sweedlerExponent k H ∣ n := by
    rw [dvd_iff, sweedlerExponent_dvd_iff]
    have e := power_involutive k H h n
    constructor
    · intro hn x
      rw [← e, hn]
      exact power_zero k H x
    · intro hn
      apply WithConv.ofConv_injective
      ext x
      rw [e, hn]
      exact (power_zero k H x).symm
  exact dvd_antisymm ((hd _).mpr dvd_rfl) ((hd _).mp dvd_rfl)

theorem exponent_eq_sweedler [CharZero k] [IsSemisimpleRing H] :
    exponent k H = sweedlerExponent k H := by
  apply exponent_eq_sweedler_of_involutive
  intro x
  have h := IntegralPairing.antipode_sq_eq_one k H
  rw [sq] at h
  exact DFunLike.congr_fun h x

end Drinfeld

end CatLib.HopfExponent
