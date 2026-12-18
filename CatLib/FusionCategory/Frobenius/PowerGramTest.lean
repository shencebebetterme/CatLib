/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:54:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerProtection
public import CatLib.FusionCategory.Frobenius.PowerRelations

/-! # Prime-power tests using the induction Gram form of the base category -/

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

/-- Apply the tensor power separately to each simple before extending
linearly. This works also for noncommutative fusion rings. -/
def powerColumn (r : I → ℤ) (N : ℕ) (j : I) : ℤ :=
  ∑ i, r i * Module.finrank ℂ (j.rep ⟶ tensorPowerObject i.rep N)

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
theorem inductionEntry_powerColumn (r : I → ℤ) (N : ℕ) (b : J) :
    inductionEntry (powerColumn r N) b = powerEntry r b N := by
  have e (i : I) : Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject i.rep N) =
      ∑ j : I, Module.finrank ℂ (j.rep ⟶ tensorPowerObject i.rep N) * R j b := by
    have swap (j : I) : R j b = Module.finrank ℂ (b.rep.1 ⟶ j.rep) :=
      simple_hom_finrank_swap ℂ j.rep b.rep.1
    simp_rw [swap]
    exact hom_finrank_image ℂ (𝟭 C) b.rep.1 _
  simp only [inductionEntry,powerColumn,powerEntry,e,Nat.cast_sum,Nat.cast_mul,
    sum_mul,mul_sum,mul_assoc]
  exact sum_comm

include hs in
/-- Without a surviving row, all pairs of prime-power columns have
Gram pairing divisible by ℓ², including at different powers. -/
theorem RowDivisorTest.gram (h : RowDivisorTest p V l) (prime : l.Prime)
    {r s : I → ℤ} (hr : ∀ j, ¬ RowWitness V l r j) (hs' : ∀ j, ¬ RowWitness V l s j)
    (k m : ℕ) : (l : ℤ)^2 ∣ inductionForm (powerColumn r (l^k)) (powerColumn s (l^m)) := by
  have dv (a : I → ℤ) (ha : ∀ j, ¬ RowWitness V l a j) (n : ℕ) (b : J) :
      (l : ℤ) ∣ inductionEntry (powerColumn a (l^n)) b := by
    rw [inductionEntry_powerColumn]
    by_contra miss
    obtain ⟨j,hj⟩ := h.power p hs prime a b n miss
    exact ha j hj
  rw [inductionForm_eq,sq]
  exact dvd_sum fun b _ => mul_dvd_mul (dv r hr k b) (dv s hs' m b)

/-- The source need not be identified in the center. Orthogonality of
the original supports and a nonzero mixed Gram pairing modulo ℓ after
powering suffice to force two different twist powers. -/
theorem RowDivisorTest.gram_twists (h : RowDivisorTest p V l) (prime : l.Prime)
    (r s : I → ℤ) (k : ℕ)
    (sep : ∀ i j, r i ≠ 0 → s j ≠ 0 → mixedGram i j = 0)
    (hit : ¬ (l : ℤ) ∣ inductionForm (powerColumn r (l^k)) s) :
    ∃ j j' : J, RowWitness V l r j ∧ RowWitness V l r j' ∧
      Z j ^ (l^k - 1) ≠ Z j' ^ (l^k - 1) := by
  rw [inductionForm_eq] at hit
  by_contra no
  apply hit
  apply dvd_sum
  intro b _
  change (l : ℤ) ∣ inductionEntry (powerColumn r (l^k)) b * inductionEntry s b
  by_cases z : inductionEntry s b = 0
  · rw [z,mul_zero]; exact dvd_zero _
  have orig : inductionEntry r b = 0 := by
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero z
    apply sum_eq_zero
    intro i _
    by_cases ri : r i = 0
    · rw [ri,zero_mul]
    have e := sep i j ri (left_ne_zero_of_mul hj)
    rw [mixedGram,← induction_gram_tensor] at e
    have le := single_le_sum (f := fun u : J => R i u * R j u)
      (fun _ _ => Nat.zero_le _) (mem_univ b)
    have pz := Nat.eq_zero_of_le_zero (le.trans_eq e)
    have nz : R j b ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hj
    simp [(mul_eq_zero.mp pz).resolve_right nz]
  apply dvd_mul_of_dvd_left
  rw [inductionEntry_powerColumn]
  by_contra miss
  exact no (h.two_twists p hs prime r b k (by rw [orig]; exact dvd_zero _) miss)

/-- A sufficient criterion for divisibility using only a mixed Gram
entry and a single surviving twist power. The virtual objects may be
chosen separately on each candidate support, e.g. inside one terminal
orbit and a disjoint component. -/
theorem of_gram_twists (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ V l, x ∉ V → JointObstruction p hs V l →
      ∃ (r u : I → ℤ) (k : ℕ), (∀ i j, r i ≠ 0 → u j ≠ 0 → mixedGram i j = 0) ∧
        ¬ (l : ℤ) ∣ inductionForm (powerColumn r (l^k)) u ∧
        ∀ j j', RowWitness V l r j → RowWitness V l r j' →
          Z j ^ (l^k - 1) = Z j' ^ (l^k - 1)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,joint,h⟩ := Residue.row_joint p hs s x fail
  obtain ⟨r,u,k,sep,hit,one⟩ := cover V l out joint
  obtain ⟨j,j',w,w',ne⟩ := h.gram_twists p hs joint.prime.prime r u k sep hit
  exact ne (one j j' w w')

end CatLib.Frobenius.Tower
