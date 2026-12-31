/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:28:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.EqualCharacteristic
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.HasGoingUp

/-! # Chains of primes supplied by independent coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000


open Cardinal

theorem chain_up (A B : Type*) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]
    {n : ℕ} (h : n ≤ ringKrullDim A) : n ≤ ringKrullDim B := by
  obtain ⟨l,rfl⟩ := Order.le_krullDim_iff.mp h
  obtain ⟨P,hP,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := B) l.head.asIdeal (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)]
      exact bot_le)
  have : P.LiesOver l.head.asIdeal := ⟨e.symm⟩
  obtain ⟨L,t,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact Order.le_krullDim_iff.mpr ⟨L,t⟩

theorem dimension {B J : Type} [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] [Finite J] {x : J → B} (h : AlgebraicIndependent ℤ x) :
    Nat.card J ≤ ringKrullDim B := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have k := h.extendScalars ℚ
  obtain ⟨s,g,inj,integral⟩ := exists_integral_inj_algHom_of_fg ℚ B
  let A := MvPolynomial (Fin s) ℚ
  let := g.toRingHom.toAlgebra
  have : IsScalarTower ℚ A B := .of_algebraMap_eq (fun i => (g.commutes i).symm)
  have : Algebra.IsIntegral A B := ⟨integral⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr inj
  have hs := k.cardinalMk_le_trdeg
  have t : IsTranscendenceBasis ℚ (algebraMap A B ∘ MvPolynomial.X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin s) ℚ).algebraMap_comp
  let := Fintype.ofFinite J
  rw [← t.cardinalMk_eq_trdeg,mk_fintype,mk_fintype] at hs
  have u : Nat.card J ≤ Nat.card (Fin s) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact_mod_cast hs
  apply chain_up A B
  apply le_trans _ (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (Fin s))
  exact (show (Nat.card J : WithBot ℕ∞) ≤ (Nat.card (Fin s) : WithBot ℕ∞) from
    by exact_mod_cast u).trans (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial)

end CatLib.Frobenius.Deformation
