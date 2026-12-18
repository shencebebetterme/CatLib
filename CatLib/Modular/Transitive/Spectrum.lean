/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:47:53 +08:00
-/
module

public import CatLib.Modular.Transitive.Level

/-! # Small spectra for the prime order powers of translation -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r

theorem short_square {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p) :
    ∃ b ∈ Finset.Icc 1 (p/2), a*a ≡ b*b [MOD p] := by
  let := Fact.mk hp
  let x := (a : ZMod p)
  have nz : x ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr ha).ne_zero
  have l := x.val_lt
  have m := (ZMod.val_ne_zero x).mpr nz
  by_cases h : x.val ≤ p/2
  · exact ⟨x.val,Finset.mem_Icc.mpr ⟨by omega,h⟩,(ZMod.natCast_eq_natCast_iff ..).mp
      (by rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val])⟩
  · let : NeZero x := ⟨nz⟩
    refine ⟨(-x).val,Finset.mem_Icc.mpr ?_,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
    · rw [ZMod.val_neg_of_ne_zero];omega
    · rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,neg_mul_neg]

namespace Action
variable (h : Action r)
include h

theorem large_prime {p : ℕ} (hp : p.Prime) (dvd : p ∣ N) : 5 ≤ p ∧ p.Coprime 24 := by
  have cop := h.level_coprime.of_dvd_left dvd
  have large : 5 ≤ p := by
    by_contra! lt
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl|rfl|rfl <;>
      revert cop <;> decide
  exact ⟨large,(cop.pow_right 3).of_dvd_right (by decide : 24 ∣ 6^3)⟩

/-- The spectrum of a prime-order power of the projective translation
is contained in a translate of the nonzero square classes. -/
theorem short_spectrum {p m : ℕ} (hp : p.Prime) (hm : N = p*m) :
    ∃ s : Finset ℂ, 2*s.card < p ∧ ∀ i, (t i)⁻¹ ^ m ∈ s := by
  let := Fact.mk hp
  obtain ⟨large,cop⟩ := h.large_prime hp ⟨m,hm⟩
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3:ℕ))
  have per := h.charge_period hc
  have pn : c^(24*N) = 1 := by rw [pow_mul,← per,pow_orderOf_eq_one]
  let z := (c^24)^m
  have zp : z^p = 1 := by unfold z;rw [← pow_mul,mul_comm,← hm,← per,pow_orderOf_eq_one]
  have zn : z ≠ 0 := by intro e; simp [e,zero_pow hp.ne_zero] at zp
  let v := ZMod.unitOfCoprime 24 cop.symm
  let k := (↑v⁻¹:ZMod p).val
  have kinv : 24*k ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    unfold k
    rw [ZMod.natCast_zmod_val]
    exact v.mul_inv
  refine ⟨(Finset.Icc 1 (p/2)).image (fun b => (z^(b*b)/z)^k),?_,fun i => ?_⟩
  · have l := Finset.card_image_le (s := Finset.Icc 1 (p/2)) (f := fun b => (z^(b*b)/z)^k)
    rw [Nat.card_Icc] at l
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  obtain ⟨σ,act⟩ := h.shift hc i
  let : NeZero (24*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (ribbonTwistLevel_pos r))⟩
  obtain ⟨a,ha,_,power⟩ := CubicMultiplier.residue σ.toRingEquiv (24*N)
  obtain ⟨b,hb,mod⟩ := short_square hp (ha.of_dvd_right
    (dvd_mul_of_dvd_right (show p ∣ N from ⟨m,hm⟩) _))
  have tz : ((t i)⁻¹ ^ m)^p = 1 := by
    rw [← pow_mul,mul_comm,← hm,inv_pow,(ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _),inv_one]
  have e : z^(b*b)/z = ((t i)⁻¹^m)^24 := by
    have g := congrArg (fun x : ℂ => (x^24)^m) act
    simp only [mul_pow,← map_pow] at g
    change σ (σ z) * ((t i)^24)^m = z at g
    have eq : σ (σ z) = z^(b*b) := by
      have h' : z^(24*N) = 1 := orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_of_pow_eq_one zp).trans (dvd_mul_of_dvd_right ⟨m,hm⟩ _))
      change σ.toRingEquiv (σ.toRingEquiv z) = _
      rw [power _ h',map_pow,power _ h',← pow_mul,pow_eq_pow_of_modEq mod zp]
    rw [eq] at g
    have nt : ((t i)^24)^m ≠ 0 := pow_ne_zero _
      (pow_ne_zero _ (Vafa.twistUnit ℂ r i).ne_zero)
    rw [inv_pow,inv_pow,pow_right_comm (t i) m 24,div_eq_iff zn]
    conv_rhs => rw [← g,mul_left_comm,inv_mul_cancel₀ nt,mul_one]
  exact Finset.mem_image.mpr ⟨b,hb,by rw [e,← pow_mul,pow_eq_pow_of_modEq kinv tz,pow_one]⟩

end Action

end CatLib.Transitive
