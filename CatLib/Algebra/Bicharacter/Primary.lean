/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:35:40 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Torsion
public import CatLib.Algebra.Bicharacter.OddClassification

/-! # Orthogonal primary components of a finite bicharacter -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

open IsSymmetricBicharacter

variable [IsNondegenerateBicharacter χ] {m d : ℕ} (cop : m.Coprime d)
include cop

theorem orthogonal (x : killed A m) (y : killed A d) : χ x y = 1 := by
  have p : χ x y ^ m = 1 := by
    rw [← nsmul_left χ,show m • x.val = 0 from x.property,map_zero_left (χ := χ)]
  have q : χ x y ^ d = 1 := by
    rw [← nsmul_right χ,show d • y.val = 0 from y.property,map_zero_right (χ := χ)]
  have u : orderOf (χ x y) ∣ m.gcd d :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one p) (orderOf_dvd_of_pow_eq_one q)
  rw [cop.gcd_eq_one,Nat.dvd_one] at u
  simpa [u] using pow_orderOf_eq_one (χ x y)

variable [Fintype A]

theorem component_nondegenerate (e : Fintype.card A = m*d) :
    IsNondegenerateBicharacter (restrict χ (killed A m)) where
  eq_zero_of_forall_eq_one x h := by
    apply Subtype.ext
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
    intro a
    obtain ⟨⟨y,z⟩,rfl⟩ := (torsionSplit A cop e).surjective a
    change χ x.val (y.val+z.val) = 1
    rw [map_add_right (χ := χ),orthogonal χ cop x z,mul_one]
    exact h y

omit cop [Fintype A] in
theorem adapted_refinement (odd : Odd m) :
    ∃ q, Refines χ q ∧ ∀ x : killed A m, q x ^ 2 = χ x x := by
  obtain ⟨q,hq⟩ := exists_refinement χ
  let t := (m-1)/2
  have ht : 2*t+1=m := by unfold t; obtain ⟨j,rfl⟩ := odd; omega
  let r (a : A) := q a ^ 2 / χ a a
  have mul (a b) : r (a+b) = r a * r b := by
    unfold r
    rw [hq a b,map_add_left (χ := χ),map_add_right (χ := χ),map_add_right (χ := χ),
      IsSymmetricBicharacter.symm (χ := χ) b a]
    apply Additive.ofMul.injective
    simp only [sq,ofMul_div,ofMul_mul]
    abel
  refine ⟨fun a => q a * r a ^ t, ?_, ?_⟩
  · intro a b
    dsimp only
    rw [hq a b,mul,mul_pow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  · intro x
    have h : r x ^ m = 1 := by
      unfold r
      rw [div_pow,pow_right_comm,hq.pow_odd odd x.property,← nsmul_left χ,
        show m • x.val = 0 from x.property,map_zero_left (χ := χ),one_pow,div_one]
    have s : (r x ^ t) ^ 2 = (r x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_mul,← pow_succ,mul_comm t,ht,h]
    rw [mul_pow,s]
    simp [r]

end CatLib.Bicharacter
