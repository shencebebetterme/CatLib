/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:45:31 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceSurjective
public import Mathlib.GroupTheory.Divisible

/-! # The sign character of a quadratic form on a finite abelian group -/
@[expose] public section
noncomputable section
namespace CatLib.QuadraticSign
open AbelianThreeCocycle
variable {B D : Type*} [CommGroup B] [CommGroup D]

def sign (q : quadraticForms B D) : B →* D :=
  MonoidHom.mk' (fun x => q.val x ^ Nat.card B) (by
    intro x y
    rw [quadratic_mul,mul_pow,mul_pow,← map_pow,pow_card_eq_one',map_one,one_mul])

theorem sign_two (q : quadraticForms B D) (x : B) : sign q x * sign q x = 1 := by
  change q.val x ^ Nat.card B * q.val x ^ Nat.card B = 1
  rw [← mul_pow,← bilinear_self,← map_pow,pow_card_eq_one',map_one]

theorem sign_diagonal (q : quadraticForms B D) (b : B →* B →* D)
    (e : ∀ x, b x x = q.val x) : sign q = 1 := by
  apply MonoidHom.ext
  intro x
  change q.val x ^ Nat.card B = 1
  rw [← e,← map_pow,pow_card_eq_one',map_one]

variable [IsCyclic B]

theorem exponents : ∃ (g : B) (l : B → ℤ), l g = 1 ∧ (∀ x, g ^ l x = x) ∧
    ∀ x y, (Nat.card B : ℤ) ∣ l x + l y - l (x*y) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := B)
  choose a ha using fun x => Subgroup.mem_zpowers_iff.mp (hg x)
  let l x := if x = g then (1 : ℤ) else a x
  have h (x : B) : g ^ l x = x := by
    by_cases e : x = g
    · simp [e,l]
    · simp [l,e,ha]
  refine ⟨g,l,by simp [l],h,fun x y => ?_⟩
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg,orderOf_dvd_iff_zpow_eq_one]
  simp [zpow_sub,zpow_add,h]

theorem diagonal_of_sign (q : quadraticForms B D) (e : sign q = 1) :
    ∃ b : B →* B →* D, ∀ x, b x x = q.val x := by
  obtain ⟨g,l,_,hl,h⟩ := exponents (B := B)
  have eq : q.val g ^ (Nat.card B : ℤ) = 1 := by
    rw [zpow_natCast]
    exact DFunLike.congr_fun e g
  have a (x y : B) : q.val g ^ l (x*y) = q.val g ^ l x * q.val g ^ l y := by
    obtain ⟨t,d⟩ := h x y
    rw [← zpow_add,← mul_inv_eq_one,← zpow_sub]
    rw [show l (x*y) - (l x+l y) = -((Nat.card B : ℤ)*t) by rw [← d]; abel,
      zpow_neg,zpow_mul,eq,one_zpow,inv_one]
  let b : B →* B →* D := MonoidHom.mk'
    (fun x => MonoidHom.mk' (fun y => q.val g ^ (l x*l y)) (fun y z => by
      simp only [mul_comm (l x),zpow_mul,a,mul_zpow]))
    (fun x y => MonoidHom.ext fun z => by
      change q.val g ^ (l (x*y)*l z) = q.val g ^ (l x*l z) * q.val g ^ (l y*l z)
      rw [zpow_mul,a,mul_zpow,zpow_mul,zpow_mul])
  exact ⟨b,fun x => (quadratic_zpow q g (l x)).symm.trans (congrArg q.val (hl x))⟩

theorem realize [Finite B] [RootableBy D ℕ] (χ : B →* D) (hχ : χ*χ = 1) :
    ∃ q : quadraticForms B D, sign q = χ := by
  obtain ⟨g,l,u,hl,h⟩ := exponents (B := B)
  obtain ⟨p,hp⟩ := RootableBy.surjective_pow D ℕ (Nat.card_pos (α := B)).ne' (χ g)
  let n : ℤ := Nat.card B
  have e : p ^ n = χ g := by simpa only [n,zpow_natCast] using hp
  have a : p ^ (n*n) = 1 := by
    rw [zpow_mul,e,← map_zpow,show g ^ n = 1 by simp [n,pow_card_eq_one'],map_one]
  have b : p ^ (2*n) = 1 := by
    rw [mul_comm,zpow_mul,e,zpow_ofNat,pow_two]
    exact DFunLike.congr_fun hχ g
  let q := diagonal B D (ofCyclicLift n l p a b h)
  have eq : sign q g = χ g := by
    change (p ^ (l g*l g)) ^ Nat.card B = χ g
    rw [u,one_mul,zpow_one]; exact hp
  exact ⟨q,MonoidHom.ext fun x => by
    conv_lhs => rw [← hl x,map_zpow,eq,← map_zpow,hl]⟩

end CatLib.QuadraticSign
