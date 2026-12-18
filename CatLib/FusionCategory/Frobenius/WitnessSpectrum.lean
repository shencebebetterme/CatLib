/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:07:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VirtualMoments
public import CatLib.FusionCategory.Frobenius.FourTwistOrder
public import CatLib.FusionCategory.Frobenius.MomentDivisor
public import CatLib.FusionCategory.Frobenius.PowerProtection

/-! # Four distinct twists on protected central restriction rows -/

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

/-- Only twists whose weighted row and some surviving entry resist
elimination by the integral fusion relations are counted. -/
def witnessSpectrum (V : Set I) (l : ℕ) (r : I → ℤ) : Finset ℂ :=
  (univ.filter (RowWitness V l r)).image (Z)

theorem RelationDivisorTest.twist_transfer (h : RelationDivisorTest p V l)
    (r : I → ℤ) (rel : Relation V r) (zero : r (fusionUnitClass ℂ) = 0)
    (m : ℤ) (eq : (∑ i, (r i : ℂ) * secondIndicator p i.rep) = m)
    (a b c t : ℂ) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    (ic : IsIntegral ℤ c) (it : IsIntegral ℤ t)
    (cover : ∀ j, RowWitness V l r j → Z j = a ∨ Z j = b ∨ Z j = c ∨ Z j = t)
    (u : ℤ) (dv : ∀ y : ℂ, IsIntegral ℤ ((1 + a*b*c*t) / y) → IsIntegral ℤ (u / y)) :
    (l : ℤ) ∣ u * m := by
  by_contra miss
  have mom := virtual_moments p hs r zero
  let f (j : J) := if Z j = a ∨ Z j = b ∨ Z j = c ∨ Z j = t then 0 else inductionEntry r j
  obtain ⟨j,hj,entry⟩ := h r rel f _ miss (by
    intro x _ mass div
    have hd : IsIntegral ℤ D := IsIntegral.sum _ fun i _ =>
      (pivotalDimension_isIntegral ℂ p i.rep).pow 2
    have realD : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
    have qd := mom.four_divisor a b c t x ia ib ic it
      (by rw [mul_div_assoc]; exact hd.mul mass) (by rw [eq,map_mul,realD,map_intCast])
      (fun j ja jb jc jt => by
        have ne : ¬ (Z j = a ∨ Z j = b ∨ Z j = c ∨ Z j = t) := by
          simp [ja,jb,jc,jt]
        simpa only [f,ite_eq_right ne] using div j)
    rw [eq,← div_div_eq_mul_div] at qd
    have v := dv _ qd
    rw [div_div_eq_mul_div] at v
    convert v using 1
    push_cast
    ring)
  by_cases e : Z j = a ∨ Z j = b ∨ Z j = c ∨ Z j = t
  · apply miss
    apply dvd_trans (hj 1 _) (one_dvd _)
    rw [show f j = 0 from ite_eq_left e,zero_smul,one_smul]
    exact Relation.zero
  apply e
  apply cover
  simpa only [RowWitness,f,ite_eq_right e] using And.intro hj entry

theorem RelationDivisorTest.four (h : RelationDivisorTest p V l)
    (r : I → ℤ) (rel : Relation V r) (zero : r (fusionUnitClass ℂ) = 0)
    (m : ℤ) (eq : (∑ i, (r i : ℂ) * secondIndicator p i.rep) = m)
    (miss : ¬ (l : ℤ) ∣ m) : 4 ≤ (witnessSpectrum p hs V l r).card := by
  have more (a b c : J) : ∃ j, RowWitness V l r j ∧
      Z j ≠ Z a ∧ Z j ≠ Z b ∧ Z j ≠ Z c := by
    by_contra! no
    have d := h.twist_transfer p hs r rel zero m eq (Z a) (Z b) (Z c) 0
      (rotation_twist_integral p hs a) (rotation_twist_integral p hs b)
      (rotation_twist_integral p hs c) isIntegral_zero
      (fun j hj => or_iff_not_imp_left.mpr fun ja => or_iff_not_imp_left.mpr fun jb =>
        .inl (no j hj ja jb)) 1 (fun y hy => by simpa using hy)
    exact miss (by simpa using d)
  have mem (j : J) (hj : RowWitness V l r j) : Z j ∈ witnessSpectrum p hs V l r :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  let u := fusionUnitClass (C := Center C) ℂ
  obtain ⟨a,ha,_⟩ := more u u u
  obtain ⟨b,hb,ba,_⟩ := more a a a
  obtain ⟨c,hc,ca,cb,_⟩ := more a b b
  obtain ⟨d,hd,da,db,dc⟩ := more a b c
  exact three_lt_card.mpr ⟨_,mem a ha,_,mem b hb,_,mem c hc,_,mem d hd,
    ba.symm,ca.symm,da.symm,cb.symm,db.symm,dc.symm⟩

theorem RelationDivisorTest.missing_four (h : RelationDivisorTest p V l)
    (test : Test V l) (x : I) (out : x ∉ V) (sd : x.rep ≅ x.repᘁ) :
    4 ≤ (witnessSpectrum p hs V l (single x)).card := by
  have ne : fusionUnitClass ℂ ≠ x := fun e => out (e ▸ test.unit)
  have sign : ∃ m : ℤ, secondIndicator p x.rep = m ∧ ¬ (l : ℤ) ∣ m := by
    have miss : ¬ (l : ℤ) ∣ 1 := fun dv =>
      (Nat.prime_iff_prime_int.mp test.prime).not_isUnit (isUnit_of_dvd_one dv)
    rcases secondIndicator_selfDual p x.rep sd with e|e
    · exact ⟨1,by simp [e],miss⟩
    exact ⟨-1,by simp [e],by simpa only [dvd_neg] using miss⟩
  obtain ⟨m,e,miss⟩ := sign
  exact h.four p hs _ (.missing _ out) (by simp [single,ne]) m
    (by simpa [single,Pi.single_apply,ite_mul] using e) miss

theorem RelationDivisorTest.four_order (h : RelationDivisorTest p V l) (prime : l.Prime)
    (r : I → ℤ) (rel : Relation V r) (zero : r (fusionUnitClass ℂ) = 0)
    (m : ℤ) (eq : (∑ i, (r i : ℂ) * secondIndicator p i.rep) = m)
    (miss : ¬ (l : ℤ) ∣ m) (a b c t : J)
    (cover : ∀ j, RowWitness V l r j → Z j = Z a ∨ Z j = Z b ∨ Z j = Z c ∨ Z j = Z t)
    {u : ℕ} (hu : u ∈ (orderOf (-(Z a * Z b * Z c * Z t))).primeFactors) :
    u = l := by
  have int := rotation_twist_integral p hs
  have ih := ((((int a).mul (int b)).mul (int c)).mul (int t)).neg
  have d := h.twist_transfer p hs r rel zero m eq _ _ _ _ (int a) (int b) (int c) (int t)
    cover u fun y hy => by
      simpa only [Int.cast_natCast] using order_prime_division ih
        (d := y) (by simpa only [sub_neg_eq_add] using hy) hu
  have dv : l ∣ u := by
    exact_mod_cast ((Nat.prime_iff_prime_int.mp prime).dvd_or_dvd d).resolve_right miss
  exact (((Nat.dvd_prime (Nat.mem_primeFactors.mp hu).1).mp dv).resolve_left prime.ne_one).symm

end CatLib.Frobenius.Tower
