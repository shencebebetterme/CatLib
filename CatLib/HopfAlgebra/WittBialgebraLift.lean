/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:49:41 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralHopfLift
public import CatLib.HopfAlgebra.AntipodeLifting
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # The geometric special fiber in EGNO 9.16.2

For the antipode-square assertion it suffices to construct a bialgebra
lift over Witt vectors after extension to the algebraic closure. Neither
uniqueness nor a lift of the antipode has to be assumed. This isolates
the existence part of Etingof–Gelaki, Theorem 2.1(i).
-/

@[expose] public section
noncomputable section
namespace CatLib
open HopfAlgebra Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v

/-- A finite free bialgebra reducing to H via the zeroth Witt coordinate. -/
def HasWittBialgebraLift (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (H : Type v) [Ring H] [Bialgebra k H] : Prop :=
  letI := (WittVector.constantCoeff : WittVector p k →+* k).toAlgebra
  ∃ (A : Type (max u v)) (_ : Ring A) (_ : Bialgebra (WittVector p k) A),
    Module.Free (WittVector p k) A ∧ Module.Finite (WittVector p k) A ∧
    Nonempty (k ⊗[WittVector p k] A ≃ₐc[k] H)

namespace IntegralPairing

/-- An integral bialgebra model suffices over any characteristic-zero
domain mapping locally to the ground field. -/
theorem antipode_sq_and_finrank_of_bialgebraLift {k H : Type*}
    [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (R L : Type*) [CommRing R] [IsDomain R] [CharZero R] [Algebra R k]
    [IsLocalHom (algebraMap R k)] [Ring L] [Bialgebra R L] [Module.Free R L] [Module.Finite R L]
    (e : k ⊗[R] L ≃ₐc[k] H) (co : IsCosemisimpleCoalgebra k H) :
    antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  let := AntipodeLifting.of_special_fiber R L k e
  exact antipode_sq_and_finrank_of_lift R L e co

section
variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- A prime vanishing on Witt vectors would have to be p, which is
irreducible and hence nonzero. -/
theorem wittVector_charZero : CharZero (WittVector p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro q hq eq
  have zero : (q : k) = 0 := by
    simpa using congrArg (WittVector.constantCoeff : WittVector p k →+* k) eq
  have same := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((CharP.cast_eq_zero_iff k p q).mp zero)
  exact (WittVector.irreducible p (k := k)).ne_zero (same.symm ▸ eq)

variable {p k} {H : Type*} [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]

/-- Apply the local lifting criterion to the Witt ring. -/
theorem antipode_sq_and_finrank_of_wittLift (h : HasWittBialgebraLift p k H)
    (co : IsCosemisimpleCoalgebra k H) :
    antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  let R := WittVector p k
  let := wittVector_charZero p k
  let := (WittVector.constantCoeff : R →+* k).toAlgebra
  let : IsLocalHom (algebraMap R k) :=
    ⟨fun a hu => WittVector.isUnit_of_coeff_zero_ne_zero a hu.ne_zero⟩
  obtain ⟨A, _, _, _, _, ⟨e⟩⟩ := h
  exact antipode_sq_and_finrank_of_bialgebraLift R A e co

end

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]

/-- Semisimplicity and cosemisimplicity survive arbitrary field extension,
including purely inseparable extensions. -/
theorem semisimple_pair_baseChange (K : Type*) [Field K] [Algebra k K]
    (co : IsCosemisimpleCoalgebra k H) :
    IsSemisimpleRing (K ⊗[k] H) ∧ IsCosemisimpleCoalgebra K (K ⊗[k] H) := by
  rw [larson_radford, trace_antipode_sq_baseChange]
  exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr
    ((larson_radford k H).mp ⟨inferInstance,co⟩)

/-- The full reduction of EGNO 9.16.2 to existence of bialgebra lifts for
semisimple and cosemisimple Hopf algebras over algebraically closed fields
of positive characteristic. -/
theorem antipode_sq_and_finrank_of_geometric_lifting
    (co : IsCosemisimpleCoalgebra k H)
    (lift : ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [IsAlgClosed K] [CharP K p]
      (D : Type (max u v)) [Ring D] [HopfAlgebra K D] [FiniteDimensional K D] [IsSemisimpleRing D],
      IsCosemisimpleCoalgebra K D → HasWittBialgebraLift p K D) :
    antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  have inv : antipode k (A := H) ^ 2 = 1 := by
    let p := ringChar k
    let := ringChar.charP k
    rcases CharP.char_is_prime_or_zero k p with hp | hp
    · let := Fact.mk hp
      let K := AlgebraicClosure k
      obtain ⟨_,hco⟩ := semisimple_pair_baseChange K co
      have h := lift p K (K ⊗[k] H) hco
      exact antipode_sq_eq_one_of_baseChange k K H (antipode_sq_and_finrank_of_wittLift h hco).1
    · let : CharP k 0 := hp ▸ (inferInstance : CharP k p)
      let := CharP.charP_to_charZero k
      exact antipode_sq_eq_one k H
  have nz := (larson_radford k H).mp ⟨inferInstance, co⟩
  rw [inv, LinearMap.trace_one] at nz
  exact ⟨inv,nz⟩

omit [IsSemisimpleRing H] in
/-- Etingof–Gelaki, Corollary 3.2(i), for every bialgebra admitting
a Witt lift. The reverse implication uses only the trace formula. -/
theorem semisimple_pair_iff_of_wittLift {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : HasWittBialgebraLift p k H) :
    IsSemisimpleRing H ∧ IsCosemisimpleCoalgebra k H ↔
      antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  constructor
  · rintro ⟨_,co⟩
    exact antipode_sq_and_finrank_of_wittLift h co
  · rintro ⟨inv,nz⟩
    rwa [larson_radford, inv, LinearMap.trace_one]

end IntegralPairing
end CatLib
