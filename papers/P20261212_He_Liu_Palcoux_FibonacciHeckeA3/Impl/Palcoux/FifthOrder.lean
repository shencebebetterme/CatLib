/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Imaginary

/-! # Exact bound on the order of the fifth-root branches

A square of a Galois permutation fixes each quadratic type.
On a primitive 25th root the fourth powers of 2 have orbit size
five, too large for any one type.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

def Middle (k : Kind) : Prop := 6 ≤ k ∧ k ≤ 9

theorem order_bound {i : L} (hi : Middle (d.kind i)) : d.count (d.kind i) < 4 := by
  obtain ⟨a,b,c,e⟩ := d.counts
  rcases (show ∀ k : Kind, Middle k → k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9
    by unfold Middle; decide) _ hi with h|h|h|h <;> rw [h] <;> omega

theorem gal_radical (σ : ℂ ≃+* ℂ) :
    σ (2*(φ : ℂ)-1) = 2*(φ : ℂ)-1 ∨ σ (2*(φ : ℂ)-1) = -(2*(φ : ℂ)-1) := by
  have e : (2*(φ : ℂ)-1)^2 = 5 := by linear_combination 4 * phi_sq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,e,map_ofNat])

theorem move (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, (∀ i, σ (d.q i) = d.q (π i) ∨ σ (d.q i) = -d.q (π i)) ∧
      ∀ i, σ (σ (d.t i)) = d.t (π i) := by
  obtain ⟨π,ε,sign,h,a⟩ := d.gal σ
  refine ⟨π,fun i => ?_,a⟩
  rw [Data.q,h]
  rcases sign i with e|e
  · exact .inl (by rw [e,one_mul]; rfl)
  exact .inr (by rw [e,neg_one_mul]; rfl)

theorem same_kind {i j : L} (hi : Middle (d.kind i))
    (h : d.q i = d.q j ∨ d.q i = -d.q j) : d.kind j = d.kind i := by
  have v (a) : 60 * d.q a = K.x (d.kind a) + K.y (d.kind a) * (2*(φ : ℂ)-1) := by
    rw [d.q_eq,d.kx,d.ky]
  rcases h with h|h
  · have e := radical (K.x (d.kind i)) (K.y (d.kind i)) (K.x (d.kind j)) (K.y (d.kind j))
      (by rw [← v,← v,h])
    exact (show ∀ a b, Middle a → (K.x a = K.x b ∧ K.y a = K.y b) → b = a
      by unfold Middle; decide +kernel) _ _ hi e
  have e := radical (K.x (d.kind i)) (K.y (d.kind i)) (-K.x (d.kind j)) (-K.y (d.kind j))
    (by rw [← v,h,Int.cast_neg,Int.cast_neg,mul_neg,v j]; ring)
  exact (show ∀ a b, Middle a → (K.x a = -K.x b ∧ K.y a = -K.y b) → b = a
    by unfold Middle; decide +kernel) _ _ hi e

theorem squared_move (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, (∀ i, Middle (d.kind i) → d.kind (π i) = d.kind i) ∧
      ∀ i, σ (σ (σ (σ (d.t i)))) = d.t (π i) := by
  obtain ⟨π,h,t⟩ := d.move (σ.trans σ)
  refine ⟨π,fun i hi => d.same_kind hi ?_,t⟩
  have e : σ (σ (d.q i)) = d.q i := by
    rw [d.q_kind,Q]
    have r : σ (σ (2*(φ : ℂ)-1)) = 2*(φ : ℂ)-1 := by
      rcases gal_radical σ with a|a
      · rw [a,a]
      rw [a,map_neg,a,neg_neg]
    simp only [map_div₀,map_add,map_intCast,map_mul,map_sub,map_ofNat,map_one] at r ⊢
    rw [r]
  simpa only [RingEquiv.trans_apply,e] using h i

theorem fifth {i : L} (hi : Middle (d.kind i)) : d.t i ^ 5 = 1 := by
  obtain ⟨e,r⟩ := d.gamma_support
  have pow : d.t i ^ (5^e) = 1 := r i (by
    rw [d.kc]
    exact (show ∀ k, Middle k → K.c k ≠ 0 by unfold Middle; decide) _ hi)
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism (show 0 < 5^e by positivity)
    (show Nat.Coprime (5^e) 2 from (by decide : Nat.Coprime 5 2).pow_left _)
  obtain ⟨π,stable,tw⟩ := d.squared_move σ.toRingEquiv
  have step (n : ℕ) :
      d.kind ((π^[n]) i) = d.kind i ∧ d.t ((π^[n]) i) = d.t i ^ 16^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(stable _ (by rw [ih.1]; exact hi)).trans ih.1,?_⟩
      rw [← tw,ih.2]
      have s : σ.toRingEquiv (d.t i) = d.t i ^ 2 := hσ _ pow
      simp only [map_pow,s,← pow_mul]
      congr 1
      rw [pow_succ]
      ring
  by_contra not_five
  have big : 25 ∣ orderOf (d.t i) := by
    obtain ⟨b,_,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr pow)
    have b2 : 2 ≤ b := by
      by_contra! h2
      apply not_five
      rw [← orderOf_dvd_iff_pow_eq_one,h]
      exact pow_dvd_pow 5 (show b ≤ 1 by omega)
    rw [h]
    exact pow_dvd_pow 5 b2
  let f : Fin 4 → ↥(d.fiber (d.kind i)) :=
    fun j => ⟨(π^[j.val]) i,(d.fiber_iff _ _).mpr (step _).1⟩
  have fin : IsOfFinOrder (d.t i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,pow⟩
  have inj : Function.Injective f := by
    intro a b h
    have eq : (π^[a.val]) i = (π^[b.val]) i := congrArg Subtype.val h
    have he : d.t i ^ 16^a.val = d.t i ^ 16^b.val := by rw [← (step _).2,← (step _).2,eq]
    have mod := (fin.pow_eq_pow_iff_modEq.mp he).of_dvd big
    exact (show ∀ j k : Fin 4, 16^j.val % 25 = 16^k.val % 25 → j = k by decide) _ _ mod
  have cnt := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at cnt
  exact (d.order_bound hi).not_ge cnt

end Modal
end Palcoux
end CatLib.MoritaClassification
