/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:45:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaloisPrimeChannel
public import Mathlib.Data.Nat.GCD.BigOperators

/-! # Relations among prime tensor powers on any set of labels

A relation modulo a prime between tensor powers lifts to a relation
between the original induction columns if the local orders avoid that
prime. Pairing any two such relations gives divisibility by the square
of the prime, testable in the ordinary fusion table.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "t" => twistScalar ℂ (R)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

/-- A relation among powers in the ordinary Grothendieck group modulo m. -/
def PowerRelation (r : I → ℤ) (m : ℕ) : Prop :=
  ∀ j : I, (m : ℤ) ∣ ∑ i : I, r i * (Module.finrank ℂ (j.rep ⟶ tensorPowerObject i.rep m) : ℤ)

omit [Fintype J] [IsFusionCategory ℂ (Center C)] in
theorem PowerRelation.pull {r : I → ℤ} {m : ℕ} (h : PowerRelation r m) (Z : C) :
    (m : ℤ) ∣ ∑ i : I, r i * (Module.finrank ℂ (Z ⟶ tensorPowerObject i.rep m) : ℤ) := by
  have e (i : I) : Module.finrank ℂ (Z ⟶ tensorPowerObject i.rep m) =
      ∑ j : I, Module.finrank ℂ (j.rep ⟶ tensorPowerObject i.rep m) *
        Module.finrank ℂ (Z ⟶ j.rep) := hom_finrank_image ℂ (𝟭 C) Z _
  simp only [e,Nat.cast_sum,Nat.cast_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact Finset.dvd_sum fun j _ => by rw [← sum_mul]; exact dvd_mul_of_dvd_left (h j) _

theorem PowerRelation.branch {r : I → ℤ} {m : ℕ} (h : PowerRelation r m)
    (prime : m.Prime) {N : ℕ} (pos : 0 < N) (cop : N.Coprime m)
    (roots : ∀ i, r i ≠ 0 → ∀ z ∈ spectrum p hs i, z ^ N = 1) (b : J) :
    (m : ℤ) ∣ ∑ i : I, r i * (B i b : ℤ) := by
  obtain ⟨π,ε,sign,transport⟩ := local_prime_transport p hs pos prime cop
  let c : ℤ := if ε b = 1 then 1 else -1
  let v (i : I) := Module.finrank ℂ ((π b).rep.1 ⟶ tensorPowerObject i.rep m)
  have sub : (m : ℤ) ∣ ∑ i, r i * (v i : ℤ) - c * ∑ i, r i * (B i b : ℤ) := by
    rw [mul_sum,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    by_cases ri : r i = 0
    · simp [ri]
    obtain ⟨k,hk⟩ := (transport i (roots i ri) b).2
    unfold v c
    rw [hk]
    split
    · exact ⟨r i * k,by push_cast; ring⟩
    · exact ⟨r i * ((B i b : ℤ) + k),by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub prime.one_le]; push_cast; ring⟩
  have div := (dvd_sub_right (show (m : ℤ) ∣ ∑ i, r i * (v i : ℤ) from h.pull (π b).rep.1)).mp sub
  unfold c at div
  split at div <;> simpa using div

/-- The integral Gram form computed entirely in the base category. -/
def inductionForm (r s : I → ℤ) : ℤ := ∑ i, ∑ j, r i * s j * (mixedGram i j : ℤ)

theorem inductionForm_eq (r s : I → ℤ) :
    inductionForm r s = ∑ b : J, (∑ i, r i * (B i b : ℤ)) * (∑ j, s j * (B j b : ℤ)) := by
  simp only [inductionForm,mixedGram,← induction_gram_tensor,Nat.cast_sum,Nat.cast_mul]
  conv_rhs =>
    simp only [sum_mul]
    rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring

theorem PowerRelation.square {r s : I → ℤ} {m : ℕ} (h : PowerRelation r m) (g : PowerRelation s m)
    (prime : m.Prime) {N : ℕ} (pos : 0 < N) (cop : N.Coprime m)
    (roots : ∀ i, r i ≠ 0 ∨ s i ≠ 0 → ∀ z ∈ spectrum p hs i, z ^ N = 1) :
    (m : ℤ)^2 ∣ inductionForm r s := by
  rw [inductionForm_eq,sq]
  exact Finset.dvd_sum fun b _ => mul_dvd_mul
    (h.branch p hs prime pos cop (fun i hi => roots i (.inl hi)) b)
    (g.branch p hs prime pos cop (fun i hi => roots i (.inr hi)) b)

include hs in
theorem PowerRelation.forces_order {r s : I → ℤ} {m : ℕ} (h : PowerRelation r m)
    (g : PowerRelation s m) (prime : m.Prime) (miss : ¬ (m : ℤ)^2 ∣ inductionForm r s) :
    ∃ i : I, (r i ≠ 0 ∨ s i ≠ 0) ∧ ∃ z ∈ spectrum p hs i, m ∣ orderOf z := by
  let U := univ.filter (fun i => r i ≠ 0 ∨ s i ≠ 0)
  let F := U.biUnion (spectrum p hs)
  have inside (i) (hi : r i ≠ 0 ∨ s i ≠ 0) (z) (hz : z ∈ spectrum p hs i) : z ∈ F :=
    mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hz⟩
  by_contra! no
  have cop : (∏ z ∈ F, orderOf z).Coprime m := by
    rw [Nat.coprime_prod_left_iff]
    intro z hz
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hz
    exact (prime.coprime_iff_not_dvd.mpr (no i (mem_filter.mp hi).2 z mem)).symm
  have pos : 0 < ∏ z ∈ F, orderOf z := by
    apply prod_pos
    intro z hz
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    exact (twistScalar_isOfFinOrder ℂ (R) j (Vafa.simpleTwist_isOfFinOrder ℂ _ j)).orderOf_pos
  apply miss (h.square p hs g prime pos cop ?_)
  exact fun i hi z hz => orderOf_dvd_iff_pow_eq_one.mp (dvd_prod_of_mem orderOf (inside i hi z hz))

theorem PowerRelation.forces_exponent {r s : I → ℤ} {m : ℕ} (h : PowerRelation r m)
    (g : PowerRelation s m) (prime : m.Prime) (miss : ¬ (m : ℤ)^2 ∣ inductionForm r s) :
    m ∣ frobeniusSchurExponent p hs := by
  obtain ⟨i,_,z,hz,dvd⟩ := h.forces_order p hs g prime miss
  obtain ⟨b,_,rfl⟩ := mem_image.mp hz
  exact dvd.trans (orderOf_dvd_iff_pow_eq_one.mpr ((ribbonTwistLevel_dvd_iff _ _).mp (dvd_refl _) b))

include hs in
theorem PowerRelation.forces_dimension {r s : I → ℤ} {m d : ℕ} (h : PowerRelation r m)
    (g : PowerRelation s m) (prime : m.Prime) (miss : ¬ (m : ℤ)^2 ∣ inductionForm r s)
    (dim : D = (d : ℂ)) : m ∣ d :=
  (cauchy_nat p hs dim prime).mpr (h.forces_exponent p hs g prime miss)

end CatLib.Frobenius.Tower
