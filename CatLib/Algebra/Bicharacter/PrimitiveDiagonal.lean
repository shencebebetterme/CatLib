/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:31:19 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Refinement
public import CatLib.Algebra.Bicharacter.Moments
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Matching primitive diagonal values of odd bicharacters -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

open IsSymmetricBicharacter

variable [Fintype A] [Fintype B] [IsNondegenerateBicharacter χ] [IsNondegenerateBicharacter ψ]

theorem kills_of_diagonal (odd : Odd (Fintype.card A)) {m : ℕ}
    (e : ∀ x, χ x x ^ m = 1) (x : A) : m • x = 0 := by
  apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
  intro y
  rw [nsmul_left χ]
  have u := e (x+y)
  rw [map_add_left (χ := χ),map_add_right (χ := χ),map_add_right (χ := χ),
    IsSymmetricBicharacter.symm (χ := χ) y x,mul_pow,mul_pow,mul_pow,e,e,one_mul,mul_one,← sq] at u
  have t : (χ x y ^ m) ^ Fintype.card A = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,pow_card,one_pow]
  obtain ⟨j,hj⟩ := odd
  rwa [hj,pow_add,pow_mul,u,one_pow,one_mul,pow_one] at t

theorem primitive_scale {z : ℂˣ} {p j d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d)
    (a : z ^ (p ^ j * d) ≠ 1) (b : z ^ (p ^ (j+1) * d) = 1) :
    orderOf ((z ^ d) ^ d) = p ^ (j+1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mul_comm,pow_mul] at a b
  have e : orderOf (z^d) = p ^ (j+1) := orderOf_eq_prime_pow a b
  rw [orderOf_pow' _ (show d ≠ 0 from fun e => hd (e.symm ▸ dvd_zero p)),e,((hp.coprime_iff_not_dvd.mpr hd).pow_left _).gcd_eq_one,Nat.div_one]

/-- A common primitive value cuts out cyclic factors of the same order
on both sides. Polarization is where oddness is needed. -/
theorem matching_line (odd : Odd (Fintype.card A)) (odd' : Odd (Fintype.card B))
    (big : 1 < Fintype.card A)
    (h : ∀ n : ℕ, (∑ a, (χ a a : ℂ)^n) = ∑ b, (ψ b b : ℂ)^n) :
    ∃ (n : ℕ) (x : A) (y : B), 1 < n ∧ n • x = 0 ∧ n • y = 0 ∧
      orderOf (χ x x) = n ∧ ψ y y = χ x x := by
  have ex : ∃ m : ℕ, 0 < m ∧ ∀ a, χ a a ^ m = 1 :=
    ⟨_,Fintype.card_pos,fun a => pow_card a a⟩
  let m := Nat.find ex
  obtain ⟨hm,kill⟩ := Nat.find_spec ex
  have km := kills_of_diagonal χ odd kill
  have km' : ∀ b : B, m • b = 0 := by
    apply kills_of_diagonal ψ odd'
    intro b
    obtain ⟨a,e⟩ := value_match (fun b => (ψ b b : ℂ)) (fun a => (χ a a : ℂ))
      (fun j => (h j).symm) b
    rw [← show χ a a = ψ b b from Units.ext e]
    exact kill a
  have ne : m ≠ 1 := by
    intro e
    have na := Fintype.one_lt_card_iff_nontrivial.mp big
    obtain ⟨x,hx⟩ := exists_ne (0 : A)
    exact hx (by simpa [show Nat.find ex = 1 from e] using km x)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨j,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  change m = _ at eq
  cases j with
  | zero => simp only [pow_zero,one_mul] at eq; exact (hd (eq ▸ hpm)).elim
  | succ j =>
    have pos : 0 < d := Nat.pos_of_ne_zero fun ed => hm.ne' (by change m = 0; rw [eq,ed,mul_zero])
    have sm : p^j*d < m := by
      rw [eq]
      exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self j)) pos
    have u := Nat.find_min ex sm
    obtain ⟨a,ha⟩ : ∃ a, χ a a ^ (p^j*d) ≠ 1 := not_forall.mp (fun t =>
      u ⟨Nat.mul_pos (pow_pos hp.pos _) pos,t⟩)
    obtain ⟨b,hb⟩ := value_match (fun a => (χ a a : ℂ)) (fun b => (ψ b b : ℂ)) h a
    refine ⟨p^(j+1),d • a,d • b,one_lt_pow₀ hp.one_lt (by omega),?_,?_,?_,?_⟩
    · rw [← mul_smul,← eq]; exact km a
    · rw [← mul_smul,← eq]; exact km' b
    · rw [nsmul_left χ,nsmul_right χ]
      exact primitive_scale hp hd ha (by rw [← eq]; exact kill a)
    · rw [nsmul_left χ,nsmul_right χ,nsmul_left ψ,nsmul_right ψ,
        show ψ b b = χ a a from Units.ext hb]

end CatLib.Bicharacter
