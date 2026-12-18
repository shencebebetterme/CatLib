/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:00:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerPhase
public import CatLib.FusionCategory.Frobenius.PairCongruences

/-! # A common sign on surviving prime-power induction columns -/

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

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
private theorem witness_of_factor (prime : l.Prime) (r : I → ℤ) (j : J)
    (c u : ℤ) (fact : inductionEntry r j = u * c) (unit : ¬ (l : ℤ) ∣ u)
    (row : Protected V l (c • PrimeOrbit.row j))
    (entry : ∃ i ∈ V, Protected V l ((c * R i j) • single i)) : RowWitness V l r j := by
  have lift (w : I → ℤ) (keep : Protected V l w) : Protected V l (u • w) := by
    intro m rel
    rw [← mul_smul] at rel
    exact ((Nat.prime_iff_prime_int.mp prime).dvd_or_dvd (keep _ rel)).resolve_right unit
  obtain ⟨i,hi,h⟩ := entry
  unfold RowWitness
  rw [fact,mul_smul]
  refine ⟨lift _ row,i,hi,?_⟩
  rw [mul_assoc,mul_smul]
  exact lift _ h

omit [Fintype I] [IsFusionCategory ℂ (Center C)] [Fintype J] in
private theorem multiple_entry {g c : ℤ} {x a : ℂ}
    (h : IsIntegral ℤ ((g : ℂ) * x / a)) (d : g ∣ c) :
    IsIntegral ℤ ((c : ℂ) * x / a) := by
  obtain ⟨u,rfl⟩ := d
  convert h.mul (isIntegral_intCast u) using 1
  push_cast
  ring

theorem RowDivisorTest.paired (h : RowDivisorTest p V l) (prime : l.Prime)
    (r s : I → ℤ) (b d : J) (k : ℕ) (t : ℂ) (ht : IsIntegral ℤ t)
    (unit : t * conj t = 1)
    (same : ∀ j, RowWitness V l r j ∨ RowWitness V l s j → Z j ^ (l^k-1) = t) :
    (l : ℤ) ∣ powerEntry r b (l^k) * powerEntry s d (l^k) -
      inductionEntry r b * inductionEntry s d := by
  by_contra miss
  let c (j : J) : ℤ := if Z j ^ (l^k-1) = t then 0 else
    (inductionEntry r j).gcd (inductionEntry s j)
  obtain ⟨j,hj,entry⟩ := h c _ miss (by
    intro a ld div
    apply paired_power_divisor p hs r s b d prime k t ht unit a ld
    intro j ne v hv
    apply multiple_entry (div j)
    simp only [c,ite_eq_right ne]
    rcases hv with e|e
    · rw [show v = r from e]; exact Int.gcd_dvd_left _ _
    rw [show v = s from e]; exact Int.gcd_dvd_right _ _)
  have ne : Z j ^ (l^k-1) ≠ t := by
    intro e
    apply miss
    apply dvd_trans (hj 1 _) (one_dvd _)
    rw [show c j = 0 from ite_eq_left e,zero_smul,one_smul]
    exact Relation.zero
  simp only [c,ite_eq_right ne] at hj entry
  apply ne
  apply same
  obtain ⟨u,v,hu,hv,live⟩ := gcd_prime_factors (inductionEntry r j) (inductionEntry s j) prime
  rcases live with hu'|hv'
  · exact .inl (witness_of_factor prime r j _ u hu hu' hj entry)
  exact .inr (witness_of_factor prime s j _ v hv hv' hj entry)

theorem witness_phase (l : ℕ)
    (S : Set (I → ℤ)) (k : ℕ)
    (same : ∀ r ∈ S, ∀ s ∈ S, ∀ j d, RowWitness V l r j → RowWitness V l s d →
      Z j ^ (l^k-1) = Z d ^ (l^k-1)) :
  ∃ t : ℂ, IsIntegral ℤ t ∧ t * conj t = 1 ∧
      ∀ r ∈ S, ∀ j, RowWitness V l r j → Z j ^ (l^k-1) = t := by
    by_cases live : ∃ r ∈ S, ∃ j, RowWitness V l r j
    · obtain ⟨s,hs',d,hd⟩ := live
      refine ⟨_,(rotation_twist_integral p hs d).pow (l^k-1),?_,
        fun r hr j hj => same r hr s hs' j d hj hd⟩
      rw [map_pow,← mul_pow,Complex.mul_conj',ribbonTwist_norm_one,Complex.ofReal_one,one_pow,one_pow]
    exact ⟨1,isIntegral_one,by simp,fun r hr j hj => (live ⟨r,hr,j,hj⟩).elim⟩

/-- There is a single sign on the entire family, even when the family
is infinite. Only the twist powers on witness rows have to agree. -/
theorem RowDivisorTest.common_sign (h : RowDivisorTest p V l) (prime : l.Prime)
    (S : Set (I → ℤ)) (k : ℕ)
    (same : ∀ r ∈ S, ∀ s ∈ S, ∀ j d, RowWitness V l r j → RowWitness V l s d →
      Z j ^ (l^k-1) = Z d ^ (l^k-1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ S, ∀ b : J,
      (l : ℤ) ∣ powerEntry r b (l^k) - ε * inductionEntry r b := by
  obtain ⟨t,ht,unit,all⟩ := witness_phase p hs l S k same
  let f (a : S × J) := powerEntry a.1.val a.2 (l^k)
  let g (a : S × J) := inductionEntry a.1.val a.2
  obtain ⟨ε,sign,congr⟩ := sign_of_pair_congruences f g prime (by
    rintro ⟨⟨r,hr⟩,b⟩ ⟨⟨s,hs'⟩,d⟩
    exact h.paired p hs prime r s b d k t ht unit
      (fun j e => e.elim (all r hr j) (all s hs' j)))
  exact ⟨ε,sign,fun r hr b => congr (⟨r,hr⟩,b)⟩

end CatLib.Frobenius.Tower
