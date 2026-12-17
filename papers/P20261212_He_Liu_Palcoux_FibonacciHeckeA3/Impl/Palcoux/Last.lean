/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.FifthCount

/-! # The ten remaining twists, Palcoux Lemma 8.2

The first three moments and Galois symmetry determine the spectrum with
multiplicity. This argument uses no prior bound on the conductor.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux
open scoped Classical goldenRatio
set_option maxHeartbeats 750000

namespace Last

private theorem interpolate {u x : ℂ} (pu : IsPrimitiveRoot u 3) (hx : x^3 = 1) (f : ℂ → ℂ) :
    3*f x = f 1 * (1+x+x^2) + f u * (1+u^2*x+u*x^2) + f (u^2) * (1+u*x+u^2*x^2) := by
  have q : 1 + u + u^2 = 0 := by simpa [Finset.sum_range_succ] using pu.geom_sum_eq_zero (by decide)
  have a : 1 + u^2 + u = 0 := by linear_combination q
  have b : 1 + u^2*u + u*u^2 = 3 := by linear_combination 2 * pu.pow_eq_one
  have c : 1 + u*u + u^2*u^2 = 0 := by linear_combination u * pu.pow_eq_one + q
  have e : 1 + u^2*u^2 + u*(u^2)^2 = 0 := by linear_combination (u + u^2) * pu.pow_eq_one + q
  have g : 1 + u*u^2 + u^2*(u^2)^2 = 3 := by linear_combination (2 + u^3) * pu.pow_eq_one
  obtain ⟨k,hk,rfl⟩ := pu.eq_pow_of_pow_eq_one hx
  interval_cases k
  · rw [pow_zero,one_pow,mul_one,mul_one,a,q]
    ring
  · rw [pow_one,q,b,c]
    ring
  · rw [e,g,← pow_mul,pow_eq_pow_of_modEq (by decide : 2*2 ≡ 1 [MOD 3]) pu.pow_eq_one,pow_one,a]
    ring

variable {L : Type*} [Fintype L] {t : L → ℂ} {w : ℂ}

private theorem cube_test (d : Layer t w) {u : ℂ} (pu : IsPrimitiveRoot u 3)
    (j : Fin 5) (k : ℕ) (len : (d.part j).card = 2*k)
    (cube : ∀ i ∈ d.part j, d.v i ^ 3 = 1) (p1 : d.P j 1 = -(k : ℂ))
    (p2 : d.P j 2 = -(k : ℂ)) (f : ℂ → ℂ) :
    d.test j f = (k : ℂ) * (f u + f (u^2)) := by
  have q : 1 + u + u^2 = 0 := by simpa [Finset.sum_range_succ] using pu.geom_sum_eq_zero (by decide)
  have s := Finset.sum_congr rfl (fun i hi => interpolate pu (cube i hi) f)
  simp only [Layer.P,Layer.test,pow_one] at p1 p2
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,p1,p2,Finset.sum_const,len,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at s
  unfold Layer.test
  linear_combination s / 3 - (k : ℂ) * (f u + f (u^2)) * q / 3

theorem evaluate (d : Layer t w) {u : ℂ} (pu : IsPrimitiveRoot u 3)
    (card : Fintype.card L = 10) (h : d.Moments) (f : ℂ → ℂ) :
    ∑ i, f (t i) = f u + f (u^2) +
      2 * (f (u*w) + f (u^2*w)) + 2 * (f (u*w^4) + f (u^2*w^4)) := by
  have c := d.count card h
  have a1 : d.P 1 1 = -2 := by rw [← sub_zero (d.P 1 1),← d.empty 2 c.b 1,h.d1]
  have a2 : d.P 1 2 = -2 := by rw [← sub_zero (d.P 1 2),← d.empty 2 c.b 2,h.d2]
  have g1 : d.P 0 1 = -1 := by linear_combination (h.c1 + a1 + d.empty 2 c.b 1)/2
  have g2 : d.P 0 2 = -1 := by linear_combination (h.c2 + a2 + d.empty 2 c.b 2)/2
  have alpha := cube_test d pu 1 2 c.a c.alpha (by simpa using a1) (by simpa using a2)
  have gamma := cube_test d pu 0 1 c.c c.gamma (by simpa using g1) (by simpa using g2)
  have no (f : ℂ → ℂ) : d.test 2 f = 0 := by simp [Layer.test, Finset.card_eq_zero.mp c.b]
  rw [d.split,gamma,alpha,no,no,alpha]
  simp

private theorem match_sums {I : Type*} [Fintype I] (f : I → ℂ) (g : L → ℂ)
    (h : ∀ p : ℂ → ℂ, ∑ i, p (g i) = ∑ j, p (f j)) :
    ∃ e : I ≃ L, ∀ i, g (e i) = f i := by
  have card (x : ℂ) : Fintype.card {i // f i = x} = Fintype.card {j // g j = x} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have a := h (fun y => if y = x then 1 else 0)
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at a
    exact_mod_cast a.symm
  let E (x : ℂ) := Fintype.equivOfCardEq (card x)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (E (f i) ⟨i,rfl⟩).property

theorem labels (z : ℂ) (prim : IsPrimitiveRoot z 60) (f : ℂ → ℂ) :
    ∑ i : Fin 10, f (z ^ twistExponent (Fin.natAdd 19 i)) =
      f (z^20) + f ((z^20)^2) +
      2 * (f ((z^20)*z^12) + f ((z^20)^2*z^12)) +
      2 * (f ((z^20)*(z^12)^4) + f ((z^20)^2*(z^12)^4)) := by
  have table : ∀ i : Fin 10, twistExponent (Fin.natAdd 19 i) =
      ![20,40,8,8,32,32,28,28,52,52] i := by decide
  simp only [table,← pow_mul,← pow_add]
  norm_num [Fin.sum_univ_succ]
  rw [pow_eq_pow_of_modEq (by decide : 68 ≡ 8 [MOD 60]) prim.pow_eq_one,
    pow_eq_pow_of_modEq (by decide : 88 ≡ 28 [MOD 60]) prim.pow_eq_one]
  ring

end Last
open Last

theorem last {L : Type*} [Fintype L] (t : L → ℂ) (z : ℂ) (prim : IsPrimitiveRoot z 60)
    (emb : (φ : ℂ) = 1+z^12+z^48) (card : Fintype.card L = 10)
    (roots : ∃ N : ℕ, 0 < N ∧ ∀ i, t i ^ N = 1)
    (gal : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm L, ∀ i, σ (σ (t i)) = t (π i))
    (one : ∑ i, t i = -(2*(φ : ℂ)-1)) (two : ∑ i, t i^2 = 2*(φ : ℂ)-1)
    (three : ∑ i, t i^3 = -2*(2*(φ : ℂ)-1)) :
    ∃ e : Fin 10 ≃ L, ∀ i, t (e i) = z ^ twistExponent (Fin.natAdd 19 i) := by
  have pu : IsPrimitiveRoot (z^20) 3 := prim.pow (by decide) rfl
  have pw : IsPrimitiveRoot (z^12) 5 := prim.pow (by decide) rfl
  obtain ⟨d⟩ := layer t pw card roots gal (by rw [one]; exact neg_ne_zero.mpr radical_ne)
  have base : z^12 + (z^12)^4 = (φ : ℂ)-1 := by rw [emb,← pow_mul]; ring
  apply match_sums
  intro f
  exact (evaluate d pu card (d.moments pw base one two three) f).trans (labels z prim f).symm

end CatLib.MoritaClassification.Palcoux
