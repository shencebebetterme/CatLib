/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:03:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IteratedSign
public import CatLib.FusionCategory.Frobenius.PowerGramTest

/-! # Detecting different surviving twist powers by the Gram form -/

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

def powerDifference (r : I → ℤ) (l k : ℕ) (ε : ℤ) (j : ℕ) : I → ℤ :=
  powerColumn r (l^(k*j)) - (ε^j) • r

/-- A condition on the fusion table alone. All differences must lie in
the radical of the Gram pairing modulo ℓ, and their pairings with one
another must vanish modulo ℓ². -/
def GramPeriod (S : Set (I → ℤ)) (l k : ℕ) : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    (∀ r ∈ S, ∀ i, ∀ u, (l : ℤ) ∣ inductionForm (powerDifference r l k ε i) u) ∧
    ∀ r ∈ S, ∀ s ∈ S, ∀ i j, (l : ℤ)^2 ∣
      inductionForm (powerDifference r l k ε i) (powerDifference s l k ε j)

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
theorem inductionEntry_powerDifference (r : I → ℤ) (l k : ℕ) (ε : ℤ) (j : ℕ) (b : J) :
    inductionEntry (powerDifference r l k ε j) b =
      powerEntry r b (l^(k*j)) - ε^j * inductionEntry r b := by
  rw [← inductionEntry_powerColumn]
  simp only [powerDifference,inductionEntry,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,
    sum_sub_distrib,mul_assoc,mul_sum]

theorem RowDivisorTest.gram_period (h : RowDivisorTest p V l) (prime : l.Prime)
    (S : Set (I → ℤ)) (k : ℕ)
    (same : ∀ r ∈ S, ∀ s ∈ S, ∀ j d, RowWitness V l r j → RowWitness V l s d →
      Z j ^ (l^k-1) = Z d ^ (l^k-1)) : GramPeriod S l k := by
  obtain ⟨ε,sign,e⟩ := h.iterated_sign p hs prime S k same
  have dv (r) (hr : r ∈ S) (i) (b : J) :
      (l : ℤ) ∣ inductionEntry (powerDifference r l k ε i) b := by
    rw [inductionEntry_powerDifference]
    exact e r hr b i
  refine ⟨ε,sign,?_,?_⟩
  · intro r hr i u
    rw [inductionForm_eq]
    exact dvd_sum fun b _ => dvd_mul_of_dvd_left (dv r hr i b) _
  intro r hr s hs' i j
  rw [inductionForm_eq,sq]
  exact dvd_sum fun b _ => mul_dvd_mul (dv r hr i b) (dv s hs' j b)

/-- Every even iteration returns the original induction column
modulo ℓ. No orthogonality to the testing object is required. -/
theorem RowDivisorTest.even_return (h : RowDivisorTest p V l) (prime : l.Prime)
    (r : I → ℤ) (k : ℕ) (same : ∀ j d, RowWitness V l r j → RowWitness V l r d →
      Z j ^ (l^k-1) = Z d ^ (l^k-1)) (i : ℕ) (even : Even i) (u : I → ℤ) :
    (l : ℤ) ∣ inductionForm (powerColumn r (l^(k*i))) u - inductionForm r u := by
  obtain ⟨ε,sign,e⟩ := h.iterated_sign p hs prime {r} k (by simpa using same)
  have eq : ε ^ i = 1 := by
    rcases sign with rfl|rfl
    · exact one_pow _
    exact even.neg_one_pow
  rw [inductionForm_eq,inductionForm_eq,← sum_sub_distrib]
  apply dvd_sum
  intro b _
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  change (l : ℤ) ∣ inductionEntry (powerColumn r (l^(k*i))) b - inductionEntry r b
  rw [inductionEntry_powerColumn]
  simpa only [eq,one_mul] using e r (by simp) b i

/-- To rule out a support, it suffices to find a family on which the
witness twists agree after powering, but both possible Gram periods
fail. One may use different families and exponents at each prime. -/
theorem of_gram_period (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ V l, x ∉ V → JointObstruction p hs V l →
      ∃ (S : Set (I → ℤ)) (k : ℕ), ¬ GramPeriod S l k ∧
        ∀ r ∈ S, ∀ u ∈ S, ∀ j d, RowWitness V l r j → RowWitness V l u d →
          Z j ^ (l^k-1) = Z d ^ (l^k-1)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,joint,h⟩ := Residue.row_joint p hs s x fail
  obtain ⟨S,k,no,same⟩ := cover V l out joint
  exact no (h.gram_period p hs joint.prime.prime S k same)

end CatLib.Frobenius.Tower
