/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:02:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SurvivingSign
public import CatLib.FusionCategory.Frobenius.PhaseExponent

/-! # Iterating prime-power rotations on surviving rows -/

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

omit [Fintype J] in
private theorem RowDivisorTest.transfer (h : RowDivisorTest p V l)
    (r : I → ℤ) (k : ℕ) (t : ℂ) (same : ∀ j, RowWitness V l r j → Z j ^ (l^k-1) = t)
    (m : ℤ) (dv : ∀ a : ℂ, IsIntegral ℤ (l * D / a) →
      (∀ j : J, Z j ^ (l^k-1) ≠ t → IsIntegral ℤ
        ((inductionEntry r j : ℂ) * pivotalDimension ℂ p j.rep.1 / a)) →
      IsIntegral ℤ (D / a * m)) : (l : ℤ) ∣ m := by
  by_contra miss
  let c (j : J) := if Z j ^ (l^k-1) = t then 0 else inductionEntry r j
  obtain ⟨j,hj,entry⟩ := h c m miss (by
    intro a ld div
    rw [mul_comm,← div_mul_eq_mul_div]
    exact dv a ld fun j ne => by simpa only [c,ite_eq_right ne] using div j)
  by_cases e : Z j ^ (l^k-1) = t
  · apply miss
    apply dvd_trans (hj 1 _) (one_dvd _)
    rw [show c j = 0 from ite_eq_left e,zero_smul,one_smul]
    exact Relation.zero
  apply e
  apply same
  simpa only [RowWitness,c,ite_eq_right e] using And.intro hj entry

/-- Linearize each tensor power separately on the original simple
labels. The sign of the first step governs the entire sequence,
including in the presence of ramification. -/
theorem RowDivisorTest.iterated_sign (h : RowDivisorTest p V l) (prime : l.Prime)
    (S : Set (I → ℤ)) (k : ℕ)
    (same : ∀ r ∈ S, ∀ s ∈ S, ∀ j d, RowWitness V l r j → RowWitness V l s d →
      Z j ^ (l^k-1) = Z d ^ (l^k-1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ S, ∀ b : J, ∀ j : ℕ,
      (l : ℤ) ∣ powerEntry r b (l^(k*j)) - ε^j * inductionEntry r b := by
  obtain ⟨t,ht,_,all⟩ := witness_phase p hs l S k same
  have start : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε = -1 → Odd (l^k)) ∧
      ∀ r ∈ S, ∀ b : J, (l : ℤ) ∣ powerEntry r b (l^k) - ε * inductionEntry r b := by
    obtain ⟨ε,sign,v⟩ := h.common_sign p hs prime S k same
    by_cases e : l = 2
    · refine ⟨1,.inl rfl,by norm_num,?_⟩
      intro r hr b
      rcases sign with rfl|rfl
      · exact v r hr b
      have aux := dvd_sub (v r hr b) (dvd_mul_right (l : ℤ) (inductionEntry r b))
      convert aux using 1
      rw [e]; push_cast; ring
    exact ⟨ε,sign,fun _ => (prime.odd_of_ne_two e).pow,v⟩
  obtain ⟨ε,sign,odd,v⟩ := start
  refine ⟨ε,sign,?_⟩
  intro r hr b j
  obtain ⟨e,eq,sgn⟩ := phase_exponent (l^k) (pow_pos prime.pos k) j ε sign odd
  rw [← pow_mul] at eq
  apply h.transfer p hs r k t (all r hr)
  intro a ld div
  have old := power_entry_phase p hs r b prime k t ht a ld div
  have step := power_entry_phase p hs r b prime (k*j) (t^e) (ht.pow e) a ld (by
    rw [eq]
    intro d ne
    exact div d (fun z => ne (by rw [pow_mul,z])))
  rw [eq,show (t ^ e)^((l^k-1)*e) = (t^(l^k-1))^(e*e) by
    rw [← pow_mul,← pow_mul]; congr 1; ring] at step
  have init := scale_dvd (u := D / a) (by rwa [div_mul_eq_mul_div,mul_comm]) (v r hr b)
  rw [← sgn]
  exact scale_iterate (ht.pow _) _ _ _ _ _ old init step

end CatLib.Frobenius.Tower
