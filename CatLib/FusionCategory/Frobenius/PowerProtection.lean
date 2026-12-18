/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:52:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorPrime
public import CatLib.FusionCategory.Frobenius.PowerEntry

/-! # Testing the support with prime-power induction columns -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "rib" => ribbonCenterOfSpherical ℂ p hs
local notation "Z" => twistScalar ℂ (rib)
local notation "q" => generalizedIndicator p (rib) (centerBraidingTwist_induced p)
open PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}

/-- Both the weighted row and at least one surviving entry resist
elimination by the integral fusion relations at the same prime. -/
def RowWitness (V : Set I) (l : ℕ) (r : I → ℤ) (j : J) : Prop :=
  Protected V l (inductionEntry r j • row j) ∧
    ∃ i ∈ V, Protected V l ((inductionEntry r j * R i j) • single i)

theorem RowDivisorTest.outside (h : RowDivisorTest p V l) (prime : l.Prime)
    (r : I → ℤ) (b : J) (k : ℕ) (hit : ¬ (l : ℤ) ∣ powerEntry r b (l^k))
    (t : ℂ) (ht : IsIntegral ℤ t) (zero : t = 0 ∨ (l : ℤ) ∣ inductionEntry r b) :
    ∃ j : J, RowWitness V l r j ∧ Z j ^ (l^k - 1) ≠ t := by
  let c (j : J) := if Z j ^ (l^k - 1) = t then 0 else inductionEntry r j
  obtain ⟨j,hj,entry⟩ := h c _ hit (by
    intro a ld div
    apply power_entry_outside p hs r b prime k t ht zero a ld
    intro j hj
    simpa only [c,ite_eq_right hj,inductionEntry,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using div j)
  have ne : Z j ^ (l^k - 1) ≠ t := by
    intro e
    apply hit
    apply dvd_trans (hj 1 _) (one_dvd _)
    rw [show c j = 0 from ite_eq_left e,zero_smul,one_smul]
    exact Relation.zero
  refine ⟨j,?_,ne⟩
  simpa only [RowWitness,c,ite_eq_right ne] using And.intro hj entry

include hs in
theorem RowDivisorTest.power (h : RowDivisorTest p V l) (prime : l.Prime)
    (r : I → ℤ) (b : J) (k : ℕ) (hit : ¬ (l : ℤ) ∣ powerEntry r b (l^k)) :
    ∃ j : J, RowWitness V l r j := by
  obtain ⟨j,w,_⟩ := h.outside p hs prime r b k hit 0 isIntegral_zero (.inl rfl)
  exact ⟨j,w⟩

/-- A channel appearing modulo ℓ at degree ℓ^k but absent modulo ℓ
at degree one requires two different surviving twist powers. -/
theorem RowDivisorTest.two_twists (h : RowDivisorTest p V l) (prime : l.Prime)
    (r : I → ℤ) (b : J) (k : ℕ) (zero : (l : ℤ) ∣ inductionEntry r b)
    (hit : ¬ (l : ℤ) ∣ powerEntry r b (l^k)) :
    ∃ j j' : J, RowWitness V l r j ∧ RowWitness V l r j' ∧
      Z j ^ (l^k - 1) ≠ Z j' ^ (l^k - 1) := by
  obtain ⟨j,w⟩ := h.power p hs prime r b k hit
  obtain ⟨j',w',ne⟩ := h.outside p hs prime r b k hit _
    ((rotation_twist_integral p hs j).pow (l^k-1)) (.inr zero)
  exact ⟨j,j',w,w',ne.symm⟩

end CatLib.Frobenius.Tower
