/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:17:49 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.ModEq

/-! # Averaging roots of unity down one prime layer

When the base conductor is even, the roots above it have relative average
zero or a multiple of a base root by a rational of absolute value at most
one half. This preserves sharp linear bounds on sums of roots of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicProjection
open Polynomial
open scoped BigOperators

/-- A power coprime to the conductor is induced on all its roots at once
by a rational automorphism of the complex numbers. -/
theorem power_automorphism {N k : ℕ} (pos : 0<N) (cop : N.Coprime k) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : ℂ, x^N=1 → σ x=x^k := by
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  have prim : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N pos.ne'
  have next := prim.pow_of_coprime k cop.symm
  obtain ⟨σ,hσ⟩ := exists_complex_lift_of_minpoly_root (prim.isIntegral pos)
    (show aeval (z^k) (minpoly ℤ z)=0 by
      rw [←cyclotomic_eq_minpoly prim pos,cyclotomic_eq_minpoly next pos]
      exact minpoly.aeval ..)
  let : NeZero N := ⟨pos.ne'⟩
  refine ⟨σ,fun x hx => ?_⟩
  obtain ⟨j,_,rfl⟩ := prim.eq_pow_of_pow_eq_one hx
  rw [map_pow,hσ,←pow_mul,←pow_mul,Nat.mul_comm]

private def average (s : Finset ℕ) (γ : ℕ → ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₗ[ℚ] ℂ :=
  (s.card : ℚ)⁻¹ • ∑ k ∈ s, (γ k).toLinearMap

private theorem card_smul_average {s : Finset ℕ} (hs : s.Nonempty) (γ : ℕ → ℂ ≃ₐ[ℚ] ℂ) (x : ℂ) :
    (s.card : ℚ) • average s γ x=∑ k ∈ s,γ k x := by
  have ne : (s.card : ℚ)≠0 := by exact_mod_cast hs.card_pos.ne'
  simp [average,smul_smul,ne,LinearMap.sum_apply]

private theorem geometric_layer {p M a : ℕ} (x : ℂ) (hx : x^(M*p)=1) (outside : x^M≠1) :
    ∑ k ∈ Finset.range p,x^(a+M*k)=0 := by
  have zero : ∑ k ∈ Finset.range p,(x^M)^k=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr outside)
    rw [zero_mul,geom_sum_mul,←pow_mul,hx,sub_self]
  simp only [pow_add,pow_mul,←Finset.mul_sum,zero,mul_zero]

/-- Fix every base root and contract every other root in the prime layer. -/
theorem prime_layer {M p : ℕ} (Mpos : 0<M) (even : 2∣M) (prime : p.Prime) :
    ∃ T : ℂ →ₗ[ℚ] ℂ, (∀ x : ℂ, x^M=1 → T x=x) ∧
      ∀ x : ℂ, x^(M*p)=1 → x^M≠1 →
        T x=0 ∨ ∃ k : ℕ, 2≤k ∧ ∃ y : ℂ, y^M=1 ∧ (k:ℚ) • T x= -y := by
  classical
  have positive := Nat.mul_pos Mpos prime.pos
  by_cases divides : p∣M
  · have cop (k : ℕ) : (M*p).Coprime (1+M*k) := by
      have c : M.Coprime (1+M*k) := by simp
      exact c.mul_left (c.coprime_dvd_left divides)
    choose γ hγ using fun k => power_automorphism positive (cop k)
    let s := Finset.range p
    have sn : s.Nonempty := ⟨0,Finset.mem_range.mpr prime.pos⟩
    refine ⟨average s γ,?_,?_⟩
    · intro x hx
      have higher : x^(M*p)=1 := by rw [pow_mul,hx,one_pow]
      have val (k : ℕ) : γ k x=x := by rw [hγ _ _ higher,pow_add,pow_mul,hx,one_pow,pow_one,mul_one]
      have h := card_smul_average sn γ x
      simp only [val,Finset.sum_const] at h
      exact (smul_right_injective ℂ (show (s.card:ℚ)≠0 by exact_mod_cast sn.card_pos.ne')) (by simpa only [Nat.cast_smul_eq_nsmul] using h)
    · intro x hx outside
      left
      have h := card_smul_average sn γ x
      simp only [hγ _ _ hx,s,geometric_layer x hx outside] at h
      exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast sn.card_pos.ne')
  · let A := Nat.chineseRemainder (prime.coprime_iff_not_dvd.mpr divides) 0 1
    let a : ℕ := A.val
    have pa : p∣a := Nat.modEq_zero_iff_dvd.mp A.property.1
    have am : a ≡ 1 [MOD M] := A.property.2
    let s := (Finset.range p).erase 0
    have sn : s.Nonempty := ⟨1,Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr prime.one_lt⟩⟩
    have card : s.card=p-1 := by simp [s,Finset.card_erase_of_mem,prime.pos]
    have cop (k : ℕ) (hk : k∈s) : (M*p).Coprime (a+M*k) := by
      obtain ⟨nz,lt⟩ := Finset.mem_erase.mp hk
      have c : a.Coprime M := Nat.coprime_of_mul_modEq_one 1 (by simpa using am)
      have ck : ¬p∣k := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) h).not_gt (Finset.mem_range.mp lt)
      apply Nat.Coprime.mul_left
      · simpa using c.symm
      · apply prime.coprime_iff_not_dvd.mpr
        intro bad
        exact (prime.dvd_mul.mp ((Nat.dvd_add_right pa).mp bad)).elim divides ck
    choose γ hγ using fun k : s => power_automorphism positive (cop k k.property)
    let g (k : ℕ) := if h : k∈s then γ ⟨k,h⟩ else AlgEquiv.refl
    have eval (x : ℂ) (hx : x^(M*p)=1) (k : ℕ) (hk : k∈s) : g k x=x^(a+M*k) := by
      simpa [g,hk] using hγ ⟨k,hk⟩ x hx
    have basepow (x : ℂ) (hx : x^M=1) : x^a=x := by
      have red (i : ℕ) : x^(i%M)=x^i := by
        conv_rhs => rw [←Nat.mod_add_div i M,pow_add,pow_mul,hx,one_pow,mul_one]
      rw [←red a,show a%M=1%M from am,red,pow_one]
    refine ⟨average s g,?_,?_⟩
    · intro x hx
      have higher : x^(M*p)=1 := by rw [pow_mul,hx,one_pow]
      have h := card_smul_average sn g x
      rw [Finset.sum_congr rfl (fun k hk => eval x higher k hk)] at h
      simp only [pow_add,pow_mul,hx,one_pow,mul_one,basepow x hx,Finset.sum_const] at h
      exact (smul_right_injective ℂ (show (s.card:ℚ)≠0 by exact_mod_cast sn.card_pos.ne')) (by simpa only [Nat.cast_smul_eq_nsmul] using h)
    · intro x hx outside
      have odd : p≠2 := fun eq => divides (eq ▸ even)
      have large := prime.two_le
      refine Or.inr ⟨s.card,by rw [card]; omega,x^a,?_,?_⟩
      · obtain ⟨j,hj⟩ := pa
        rw [←pow_mul,hj,show p*j*M=M*p*j by ring,pow_mul,hx,one_pow]
      · rw [card_smul_average sn,Finset.sum_congr rfl (fun k hk => eval x hx k hk)]
        have h := Finset.sum_erase_add (s:=Finset.range p) (fun k => x^(a+M*k)) (Finset.mem_range.mpr prime.pos : 0∈Finset.range p)
        rw [geometric_layer x hx outside] at h
        simpa [s] using eq_neg_of_add_eq_zero_left h

/-- A sharp linear bound on roots at an even conductor extends to any
multiple. Equality forces the root to have belonged to the base conductor. -/
theorem extend_bound {M : ℕ} (pos : 0<M) (even : 2∣M) (f : ℂ →ₗ[ℚ] ℚ)
    (bound : ∀ x : ℂ, x^M=1 → |f x|≤1) {n : ℕ} (hn : 0<n) :
    ∃ g : ℂ →ₗ[ℚ] ℚ, (∀ x : ℂ, x^M=1 → g x=f x) ∧
      (∀ x : ℂ, x^(M*n)=1 → |g x|≤1) ∧
      ∀ x : ℂ, x^(M*n)=1 → g x=1 → x^M=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · subst n
      exact ⟨f,fun _ _ => rfl,by simpa using bound,fun _ hx _ => by simpa using hx⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime one
    obtain ⟨k,hk⟩ := Nat.minFac_dvd n
    have kp : 0<k := by by_contra! e; simp [show k=0 by omega] at hk; omega
    have kn : k<n := by rw [hk]; exact lt_mul_of_one_lt_left kp hp.one_lt
    obtain ⟨g,fix,le,eq⟩ := ih k kn kp
    obtain ⟨T,fixed,contract⟩ := prime_layer (Nat.mul_pos pos kp) (dvd_mul_of_dvd_left even _) hp
    have exp : M*n=(M*k)*p := by rw [hk]; dsimp [p]; ring
    have strict (x : ℂ) (hx : x^(M*n)=1) (ne : x^(M*k)≠1) : |g (T x)|<1 := by
      rw [exp] at hx
      rcases contract x hx ne with z | ⟨j,big,y,hy,hj⟩
      · simp [z]
      · have step := congrArg g hj
        simp only [map_smul,map_neg,smul_eq_mul] at step
        have ab := congrArg abs step
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j),abs_neg] at ab
        have twice : (2:ℚ)≤j := by exact_mod_cast big
        by_contra! bad
        nlinarith only [le y hy,ab,mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α:=ℚ) j),twice]
    refine ⟨g.comp T,fun x hx => ?_,fun x hx => ?_,fun x hx eq1 => ?_⟩
    · change g (T x)=f x
      rw [fixed x (by rw [pow_mul,hx,one_pow]),fix x hx]
    · change |g (T x)|≤1
      by_cases ne : x^(M*k)=1
      · rw [fixed x ne]; exact le x ne
      · exact (strict x hx ne).le
    · change g (T x)=1 at eq1
      by_cases ne : x^(M*k)=1
      · exact eq x ne (by rwa [fixed x ne] at eq1)
      · have lt := strict x hx ne
        rw [eq1,abs_one] at lt
        exact (lt_irrefl _ lt).elim

end CatLib.CyclotomicProjection
