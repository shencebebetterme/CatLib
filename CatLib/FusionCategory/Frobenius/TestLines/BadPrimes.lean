/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:24:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.IntegralLines

/-! # Only finitely many primes identify distinct polynomials
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Finite J]
    {H D : k[X]} {P : Ideal k[X]} {u : J → k[X]}

def badPrimes (D : k[X]) : Set (Ideal k[X]) := {P | P.IsPrime ∧ D ∈ P}

theorem maximal (nz : D ≠ 0) (m : P ∈ badPrimes D) : P.IsMaximal :=
  m.1.isMaximal (fun e => nz (Ideal.mem_bot.mp (e ▸ m.2)))

theorem bad_finite (nz : D ≠ 0) : (badPrimes D).Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Ideal.span {D})).subset ?_
  intro P m
  refine ⟨⟨m.1,(Ideal.span_singleton_le_iff_mem _).mpr m.2⟩,?_⟩
  intro Q h sub
  exact ((maximal nz (P := Q) ⟨h.1,(Ideal.span_singleton_le_iff_mem _).mp h.2⟩).eq_of_le
    m.1.ne_top sub).ge

theorem bad_difference (u : J → k[X]) :
    ∃ D : k[X], D ≠ 0 ∧ ∀ i b, u i ≠ u b → u i - u b ∣ D := by
  let _ := Fintype.ofFinite J
  let a (i b) := if u i = u b then (1:k[X]) else u i - u b
  let D := ∏ i, ∏ b, a i b
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
    (fun b _ => ?_)),fun i b h => ?_⟩
  · unfold a
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr ‹_›
  have t : a i b ∣ D := dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  simpa [a,h] using t


theorem scalar_choice [Finite k] (large : Nat.card J < Nat.card k)
    (prime : P.IsPrime) (guard : H ∉ P) (u : J → k[X]) :
    ∃ a : k, ∀ j, u j + H*C a ∉ P := by
  by_contra! h
  choose f hf using h
  apply large.not_ge
  apply Nat.card_le_card_of_injective f
  intro a b e
  have m := P.sub_mem (hf a) (hf b)
  rw [e,add_sub_add_left_eq_sub,← mul_sub,← map_sub] at m
  have c := (prime.mem_or_mem m).resolve_left guard
  by_contra ne
  have t : C (a-b) * C (a-b)⁻¹ ∈ P := P.mul_mem_right _ c
  rw [← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr ne),map_one] at t
  exact prime.one_notMem t

theorem avoid [Finite k] (large : Nat.card J < Nat.card k) (H : k[X])
    (u : J → k[X]) (nz : D ≠ 0) :
    ∃ f : k[X], ∀ P ∈ badPrimes D, H ∉ P → ∀ j, u j + H*f ∉ P := by
  let S := {P ∈ badPrimes D | H ∉ P}
  have fin : S.Finite := (bad_finite nz).subset (fun _ m => m.1)
  have := fin.to_subtype
  choose a ha using fun i : S => scalar_choice large i.2.1.1 i.2.2 u
  let I := fun i : S => i.val
  have pair : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    intro i j ne
    have := maximal nz i.2.1
    have := maximal nz j.2.1
    exact Ideal.isCoprime_of_isMaximal (fun e => ne (Subtype.ext e))
  obtain ⟨f,hf⟩ := Ideal.exists_forall_sub_mem_ideal (I := I) pair (fun i => C (a i))
  refine ⟨f,fun P h m j v => ?_⟩
  let i : S := ⟨P,h,m⟩
  apply ha i j
  have q := P.sub_mem v (P.mul_mem_left H (hf i))
  rw [mul_sub,add_sub_assoc,sub_sub_cancel] at q
  exact q

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
