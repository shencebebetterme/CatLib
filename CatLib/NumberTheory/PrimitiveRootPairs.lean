/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:15:00 +08:00
-/
module

public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Counting complex primitive-root parameters up to inversion -/

@[expose] public section
namespace Complex
open Finset
open scoped Classical

/-- Every fiber consists of one primitive root and its distinct reciprocal. -/
theorem natCard_primitivePairs {n : ℕ} (h : 2 < n) (f : ℂ → ℂ)
    (hf : ∀ x y : ℂ, IsPrimitiveRoot x n → IsPrimitiveRoot y n →
      (f x = f y ↔ x = y ∨ x = y⁻¹)) :
    Nat.card {t : ℂ // ∃ z : ℂ, IsPrimitiveRoot z n ∧ t = f z} = n.totient / 2 := by
  let T := primitiveRoots n ℂ
  have ht {z : ℂ} : z ∈ T ↔ IsPrimitiveRoot z n := mem_primitiveRoots (by omega)
  let e : {t : ℂ // ∃ z : ℂ, IsPrimitiveRoot z n ∧ t = f z} ≃ T.image f :=
    Equiv.subtypeEquivRight fun t => by
      rw [mem_image]
      exact exists_congr fun z => and_congr ht.symm eq_comm
  have pair (t : ℂ) (a : t ∈ T.image f) : {z ∈ T | f z = t}.card = 2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp a
    have p := ht.mp hz
    have nz := p.ne_zero (by omega)
    have ne : z ≠ z⁻¹ := by
      intro b
      exact p.pow_ne_one_of_pos_of_lt (by decide) h (by
        rw [sq]
        exact (congrArg (z * ·) b).trans (mul_inv_cancel₀ nz))
    have eq : {w ∈ T | f w = f z} = {z,z⁻¹} := by
      ext w
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · exact fun ⟨hw,q⟩ => (hf w z (ht.mp hw) p).mp q
      rintro (rfl|rfl)
      · exact ⟨hz,rfl⟩
      exact ⟨ht.mpr p.inv,(hf _ _ p.inv p).mpr (Or.inr rfl)⟩
    rw [eq,card_pair ne]
  have c : T.card = (T.image f).card * 2 :=
    (card_eq_sum_card_image f T).trans (sum_const_nat pair)
  have t : T.card = n.totient := Complex.card_primitiveRoots n
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  omega

end Complex
