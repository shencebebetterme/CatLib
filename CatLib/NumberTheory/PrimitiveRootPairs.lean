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

/-- At order greater than two an orientation and its reverse are distinct. -/
theorem primitive_ne_inv {n : ℕ} (h : 2 < n) {z : ℂ} (p : IsPrimitiveRoot z n) :
    z ≠ z⁻¹ := by
  intro b
  exact p.pow_ne_one_of_pos_of_lt (by decide) h (by
    rw [sq]
    exact (congrArg (z * ·) b).trans (mul_inv_cancel₀ (p.ne_zero (by omega))))

/-- A surjection on a family indexed by primitive roots has two-element
fibers when it identifies precisely reciprocal parameters. -/
theorem natCard_primitivePair_fiber {X Y : Type*} {n : ℕ} (h : 2 < n)
    (e : X ≃ {z : ℂ // IsPrimitiveRoot z n}) (f : X → Y) (surj : Function.Surjective f)
    (hf : ∀ x y, f x = f y ↔ (e x).val = (e y).val ∨ (e x).val = (e y).val⁻¹)
    (a : Y) : Nat.card {x // f x = a} = 2 := by
  obtain ⟨y,rfl⟩ := surj a
  let b : {z : ℂ // IsPrimitiveRoot z n} := ⟨(e y).val⁻¹,(e y).property.inv⟩
  have ne : e y ≠ b := fun w => primitive_ne_inv h (e y).property (congrArg Subtype.val w)
  let pair : Finset {z : ℂ // IsPrimitiveRoot z n} := {e y,b}
  let u : {x // f x = f y} ≃ pair :=
    e.subtypeEquiv (fun x => by
      rw [hf,mem_insert,mem_singleton,Subtype.ext_iff,Subtype.ext_iff])
  rw [Nat.card_congr u,Nat.card_eq_fintype_card,Fintype.card_coe,card_pair ne]

/-- Count the image of a parameter that forgets precisely the orientation. -/
theorem natCard_primitivePairs {n : ℕ} (h : 2 < n) (f : ℂ → ℂ)
    (hf : ∀ x y : ℂ, IsPrimitiveRoot x n → IsPrimitiveRoot y n →
      (f x = f y ↔ x = y ∨ x = y⁻¹)) :
    Nat.card {t : ℂ // ∃ z : ℂ, IsPrimitiveRoot z n ∧ t = f z} = n.totient / 2 := by
  let X := {z : ℂ // IsPrimitiveRoot z n}
  let Y := {t : ℂ // ∃ z : ℂ, IsPrimitiveRoot z n ∧ t = f z}
  let F : X → Y := fun z => ⟨f z, z, z.property, rfl⟩
  have onto : Function.Surjective F := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩, rfl⟩
  have card := natCard_primitivePair_fiber h (Equiv.refl X) F onto
    (fun x y => Subtype.ext_iff.trans (hf x y x.property y.property))
  let : NeZero n := ⟨by omega⟩
  have c : Nat.card X = n.totient := natCard_isPrimitiveRoot n
  let : Finite X := (Nat.card_pos_iff.mp (c.symm ▸ Nat.totient_pos.mpr (by omega))).2
  let : Finite Y := Finite.of_surjective F onto
  let := Fintype.ofFinite Y
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv F).symm, Nat.card_sigma] at c
  simp only [card, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at c
  change Nat.card Y = n.totient / 2
  omega

end Complex
