/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:45:16 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.LevelIndex
public import CatLib.Models.WZW.OddOrthogonal.Progression
public import CatLib.Models.WZW.OddOrthogonal.Family

/-! # Galois detection along the full family of orthogonal progressions -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}

open DynkinType Signature
variable (hn : 2 ≤ n) (σ : ℂ ≃+* ℂ)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "V" => Weight.vacuum (B n hn) (2*n+1)
local instance : Fintype ((T).LevelGroup (K)) := (T).groupFintype (K)

theorem prefactor_stable (o : Odd n) (e : σ (√n : ℂ) = (√n : ℂ)) :
    σ (prefactor hn : ℂ) = (prefactor hn : ℂ) := by
  have sq : √(↑(4*(4*n)^n:ℕ):ℝ) = 2*(2*√n)^n := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow (2:ℝ),← pow_mul,mul_comm n,pow_mul,mul_pow (2:ℝ),Real.sq_sqrt (by positivity)]
    push_cast
    norm_num
  unfold prefactor
  rw [← Nat.card_eq_fintype_card,group_order hn o,sq]
  push_cast
  rw [map_div₀,map_pow,map_mul,map_pow,map_mul,map_ofNat,e]

include hn in
theorem root_stable (o : Odd n) (e : onRoots σ n 1) :
    σ (√n : ℂ) = (√n : ℂ) := by
  obtain ⟨m,len⟩ := o
  rw [two_mul] at len
  rw [← sine_root len,Complex.ofReal_prod,map_prod]
  apply prod_congr rfl
  intro j _
  have h : sine n (8*(j+1)) = sin ((↑(j+1:ℕ))*π/n) := by
    unfold sine
    rw [Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    field_simp
  rw [← h,Complex.ofReal_mul,Complex.ofReal_ofNat,map_mul,map_ofNat,
    substitute hn σ (by decide) e,one_mul]

theorem signature_stable (o : Odd n) (e : onRoots σ n 1) :
    fp σ (quantumClass (T) (K)) = 0 := by
  have u := prefactor_stable hn σ o (root_stable hn σ o e)
  have eq : σ ((T).vacuumEntry (K) (V) : ℂ) = ((T).vacuumEntry (K) (V) : ℂ) := by
    rw [vacuum_eq]
    simp only [Complex.ofReal_mul,Complex.ofReal_prod,map_mul,map_prod,u,
      substitute hn σ (by decide : 1%4=1) e,one_mul]
  have p := vacuumEntry_pos (T) (K) (V)
  rw [quantum_sign _ _ σ p.ne' eq,ite_eq_left p]

namespace Progression
local notation "k" => 4*l+1
local notation "r" => rank l t

theorem odd (l t : ℕ) : Odd (rank l t) := by
  refine ⟨(4*t+1)*l+t,?_⟩
  unfold rank
  ring

theorem big (hl : l%4=2) (t : ℕ) : 2 ≤ rank l t := by unfold rank; omega

def member (hl : l%4=2) (t : ℕ) : WittGroup ℂ :=
  quantumClass (.B (rank l t) (big hl t)) (2*rank l t+1)

theorem moved (hl : l%4=2) (h : onRoots σ (r) ((k)+8*(r))) :
    fp σ (member hl t) ≠ 0 := by
  have even : Even l := Nat.even_iff.mpr (by omega)
  have u := prefactor_stable (big hl t) σ (odd l t) (root_fixed (big hl t) even σ h)
  let x := prefactor (big hl t) * ((∏ i ∈ range (r), image l t (2*i+1)) *
    ∏ i : Fin (r), ∏ j ∈ range (2*((r)-1-i.val)), image l t (2*(j+1)))
  have neg : x < 0 := mul_neg_of_pos_of_neg (prefactor_pos (big hl t))
    (mul_neg_of_neg_of_pos (short even) (prod_pos fun i _ => long i))
  have eq : σ ((B (r) (big hl t)).vacuumEntry (2*(r)+1) (Weight.vacuum _ _) : ℂ) = x := by
    rw [vacuum_eq]
    unfold x
    simp only [Complex.ofReal_mul,Complex.ofReal_prod,map_mul,map_prod,u,apply_sine (big hl t) σ h]
  rw [member,quantum_sign _ _ σ neg.ne eq,ite_eq_right neg.not_gt]
  exact (by decide : Additive.ofMul (-1 : ℤˣ) ≠ 0)

theorem cop16 (l t : ℕ) : (rank l t).Coprime 16 :=
  (Nat.coprime_two_right.mpr (odd l t)).pow_right 4

theorem cop_step (l t : ℕ) : (rank l t).Coprime (4*l+1) := by
  have h : 2*rank l t ≡ 1 [MOD 4*l+1] := by rw [twice]; simp [Nat.ModEq]
  exact Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (h.gcd_eq.trans (by simp))

theorem isolate (hl : l%4=2) {m : ℕ} (pos : 0 < m) (cop : (r).Coprime m) :
    ∃ σ : ℂ ≃+* ℂ, onRoots σ (r) ((k)+8*(r)) ∧ ∀ z : ℂ, z^(16*m) = 1 → σ z = z := by
  have rb := (cop16 l t).mul_right cop
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder rb (k) 1
  have ca : ((r)*(16*m)).Coprime u :=
    ((show Nat.Coprime u (r) from hu.gcd_eq.trans (cop_step l t).symm).mul_right
      (show Nat.Coprime u (16*m) from hv.gcd_eq.trans (by simp))).symm
  have p := big hl t
  obtain ⟨f,ef⟩ := CyclotomicProjection.power_automorphism (by positivity) ca
  have act (d : ℕ) (hd : d ∣ (r)*(16*m)) (z : ℂ) (hz : z^d = 1) : f z = z^u := by
    obtain ⟨v,e⟩ := hd
    exact ef z (by rw [e,pow_mul,hz,one_pow])
  refine ⟨f.toRingEquiv,fun z hz => (act (16*(r)) ?_ z hz).trans
    (pow_eq_pow_of_modEq ?_ hz),fun z hz => ?_⟩
  · rw [mul_comm 16]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (cop16 l t).symm).mp
    have h16 : u ≡ 1 [MOD 16] := hv.of_dvd (dvd_mul_right _ _)
    have ho := Nat.odd_iff.mp (odd l t)
    exact ⟨h16.trans (by unfold Nat.ModEq; omega),hu.trans (Nat.modEq_add_mul_modulus_iff.mpr
      (Nat.ModEq.refl _))⟩
  exact (act _ (dvd_mul_left _ _) z hz).trans ((pow_eq_pow_of_modEq hv hz).trans (pow_one z))

end Progression
end CatLib.WZW.TypeB
