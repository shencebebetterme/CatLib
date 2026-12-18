/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:49:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WindingDivisor
public import CatLib.FusionCategory.Frobenius.SpectrumFrobenius

/-! # Divisors of prime-power tensor multiplicities at arbitrary central sources -/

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

def powerEntry (r : I → ℤ) (b : J) (N : ℕ) : ℤ :=
  ∑ i, r i * Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject i.rep N)

/-- Normalize all rotations at one source by the same root of its twist.
The resulting virtual trace recovers the virtual multiplicity by Frobenius. -/
theorem winding_frobenius_phase (r : I → ℤ) (b : J) {l : ℕ} (prime : l.Prime) (k : ℕ)
    {n : ℕ} (en : n + 1 = l ^ k) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ z ^ (n + 1) = Z b ∧
      let t := z * ∑ i, (r i : ℂ) * q b i.rep n 1
      IsIntegral ℤ t ∧ ∃ c : ℂ, IsIntegral ℤ c ∧
        t ^ (l ^ k) - (powerEntry r b (n+1) : ℂ) = l * c := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (Z b) (Nat.succ_pos n)
  refine ⟨z,IsIntegral.of_pow (Nat.succ_pos n) (by rw [hz]; exact rotation_twist_integral p hs b),hz,?_⟩
  let A (i : I) := z • (generalizedRotationUnit p (rib)
    (centerBraidingTwist_induced p) b i.rep n).val
  have pow (i : I) : A i ^ (l ^ k) = 1 := by
    unfold A
    rw [← en,smul_pow,hz,generalizedRotationUnit_val,
      generalizedRotationLinear_pow_simple p (rib) (centerBraidingTwist_induced p) b i.rep n,
      smul_smul,mul_inv_cancel₀ (centerTwistScalar_ne_zero (rib) b),one_smul]
  let : NeZero (l^k) := ⟨(pow_pos prime.pos k).ne'⟩
  choose w hw tr using fun i => finite_order_trace_spectrum (A i) (pow i)
  have eq (i : I) : ∑ j, w i j = z * q b i.rep n 1 := by
    simpa only [pow_one,A,map_smul,smul_eq_mul,generalizedIndicator,zpow_one] using (tr i 1).symm
  have h := spectrum_frobenius r _ prime k w hw
  dsimp only at h ⊢
  simp_rw [eq,← mul_left_comm z (r _ : ℂ),← mul_sum] at h
  simpa only [powerEntry,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using h

theorem winding_frobenius (r : I → ℤ) (b : J) {l : ℕ} (prime : l.Prime) (k : ℕ)
    {n : ℕ} (en : n + 1 = l ^ k) :
    ∃ z : ℂ, IsIntegral ℤ z ∧
      let t := z * ∑ i, (r i : ℂ) * q b i.rep n 1
      IsIntegral ℤ t ∧ ∃ c : ℂ, IsIntegral ℤ c ∧
        t ^ (l ^ k) - (powerEntry r b (n+1) : ℂ) = l * c := by
  obtain ⟨z,hz,_,h⟩ := winding_frobenius_phase p hs r b prime k en
  exact ⟨z,hz,h⟩

theorem power_entry_outside (r : I → ℤ) (b : J) {l : ℕ} (prime : l.Prime) (k : ℕ)
    (t : ℂ) (htwist : IsIntegral ℤ t)
    (zero : t = 0 ∨ (l : ℤ) ∣ ∑ i, r i * R i b)
    (a : ℂ) (ld : IsIntegral ℤ (l * D / a))
    (div : ∀ j : J, Z j ^ (l ^ k - 1) ≠ t → IsIntegral ℤ
      ((∑ i, (r i : ℂ) * R i j) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ ((powerEntry r b (l^k) : ℂ) * D / a) := by
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos prime.pos k).ne'
  obtain ⟨z,hz,ht,c,hc,eq⟩ := winding_frobenius p hs r b prime k en.symm
  have corr : IsIntegral ℤ (t * (D * (∑ i, (r i : ℂ) * q b i.rep 0 1)) / a) := by
    rcases zero with e | ⟨m,hm⟩
    · rw [e,zero_mul,zero_div]
      exact isIntegral_zero
    have deg (i : I) : q b i.rep 0 1 = (R i b : ℂ) * (Z b)⁻¹ := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,generalizedIndicator_degree_one,pow_one,
        ← simple_hom_finrank_swap ℂ i.rep b.rep.1]
      rfl
    have inv : IsIntegral ℤ ((Z b)⁻¹) := by
      obtain ⟨u,hu,h⟩ := (twistScalar_isOfFinOrder ℂ (rib) b
        (Vafa.simpleTwist_isOfFinOrder ℂ _ b)).exists_pow_eq_one
      exact IsIntegral.of_pow hu (by rw [inv_pow,h,inv_one]; exact isIntegral_one)
    have val : (∑ i, (r i : ℂ) * R i b) = (l : ℂ) * m := by exact_mod_cast hm
    simp_rw [deg,← mul_assoc (r _ : ℂ),← sum_mul,val]
    convert ((ld.mul htwist).mul (isIntegral_intCast m)).mul inv using 1
    ring
  have diff := winding_difference p hs r b n a t htwist
    (fun j hj => div j (by simpa only [en,Nat.succ_sub_one] using hj))
  rw [sub_div] at diff
  have h := (show IsIntegral ℤ (D * (∑ i, (r i : ℂ) * q b i.rep n 1) / a) by
    simpa only [sub_add_cancel] using diff.add corr).mul hz
  change l ^ k = n + 1 at en
  rw [← en] at eq
  have e := congrArg (fun w => (z * ∑ i, (r i : ℂ) * q b i.rep n 1) ^ (l^k) - w) eq
  rw [sub_sub_cancel] at e
  rw [e]
  convert (h.mul (ht.pow n)).sub (ld.mul hc) using 1
  rw [en, pow_succ]
  ring

include hs in
theorem power_entry_divisor (r : I → ℤ) (b : J) {l : ℕ} (prime : l.Prime) (k : ℕ)
    (a : ℂ) (ld : IsIntegral ℤ (l * D / a))
    (div : ∀ j : J, IsIntegral ℤ
      ((∑ i, (r i : ℂ) * R i j) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ ((powerEntry r b (l^k) : ℂ) * D / a) := by
  exact power_entry_outside p hs r b prime k 0 isIntegral_zero (.inl rfl) a ld (fun j _ => div j)

end CatLib.Frobenius.Tower
