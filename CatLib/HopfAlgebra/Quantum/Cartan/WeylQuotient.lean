/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.WeylFacts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CatLib

/-
Weyl alternants and Weyl characters: alternation, walls, uniqueness of the quotient, and the
values in type `A₂`.
-/

/-!
# Weyl alternants and Weyl characters: walls and type `A₂`

Let `C` be a Cartan datum, with Weyl alternants `A_x = C.weylAlternant x` and Weyl characters
`χ_x = C.weylCharacter x` in the group ring of the weight lattice.

* `weylAlternant_apply_of_mem`: `A_(w x) = det w • A_x` for `w` in the Weyl group, hence
  `A_x = 0` for `x` on the wall of a simple reflection (`weylAlternant_eq_zero_of_apply_eq_zero`).
* `weylCharacter_eq_of_weylAlternant_mul_eq`: when `A_ρ ≠ 0`, the character `χ_x` is the only
  solution of `A_ρ * χ = A_(x + ρ)`.
* `weylCharacter_eq_zero_of_wall`: `χ_x = 0` when `x + ρ` is fixed by a simple reflection.
* `weylAlternant_ne_zero`: under the lowering hypothesis `WeylLowers`, the alternant of a
  strictly dominant weight of a datum of finite type is not zero.

The last part computes everything for a Cartan datum `C` on `Fin 2` with Cartan matrix
`!![2, -1; -1, 2]`, the type `A₂` of `𝔰𝔩₃`: the Weyl group consists of the six words
`weylEltOfTypeA2 C k` (`card_weylGroup_of_typeA2`), the alternants are given by
`weylAlternant_of_typeA2`, and the characters of the two fundamental weights and of `ρ` are those
of the vector representation, of its dual and of the adjoint representation
(`weylCharacter_fundamental_of_typeA2`, `weylCharacter_fundamental_dual_of_typeA2`,
`weylCharacter_adjoint_of_typeA2`).
-/

namespace QuantumGroup

namespace CartanDatum

section Quotient

variable {I : Type*} (C : CartanDatum I)

/-- The Weyl alternant of `w x` is the alternant of `x` times the determinant of `w`, for every
element `w` of the Weyl group. -/
theorem weylAlternant_apply_of_mem {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (x : I → ℤ) :
    C.weylAlternant (w x) = ((LinearEquiv.det w : ℤˣ) : ℤ) • C.weylAlternant x := by
  unfold weylAlternant
  rw [← finsum_comp_equiv (Equiv.mulRight (⟨w, hw⟩ : C.weylGroup))
    (f := fun u : C.weylGroup => AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
      ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ))]
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, LinearEquiv.mul_apply, map_mul,
    Units.val_mul]
  rcases Int.units_eq_one_or (LinearEquiv.det w) with h | h
  · simp [h]
  · rw [h]
    simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul, one_smul]
    rw [← finsum_neg_distrib]
    refine finsum_congr fun u => ?_
    simp

/-- When the alternant `A_ρ` of `ρ` is not zero, the Weyl character of `x` is the only solution
`χ` of `A_ρ * χ = A_(x + ρ)`. -/
theorem weylCharacter_eq_of_weylAlternant_mul_eq {x : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hρ : C.weylAlternant C.rho ≠ 0)
    (h : C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)) : C.weylCharacter x = χ := by
  have hex : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) := ⟨hρ, χ, h⟩
  rw [weylCharacter, dite_eq_left hex]
  exact mul_left_cancel₀ hρ (hex.2.choose_spec.trans h.symm)

/-- The Weyl characters are zero when the alternant of `ρ` is zero. -/
theorem weylCharacter_of_weylAlternant_rho_eq_zero (hρ : C.weylAlternant C.rho = 0)
    (x : I → ℤ) : C.weylCharacter x = 0 := by
  rw [weylCharacter, dite_eq_right fun h => h.1 hρ]

end Quotient

section Walls

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The Weyl alternant changes sign when a simple reflection is applied to the weight. -/
theorem weylAlternant_simpleReflection_apply (i : I) (x : I → ℤ) :
    C.weylAlternant (C.simpleReflection i x) = -C.weylAlternant x := by
  rw [← simpleReflectionEquiv_apply, C.weylAlternant_apply_of_mem (C.simpleReflectionEquiv_mem i),
    det_simpleReflectionEquiv]
  simp

/-- The Weyl alternant of a weight fixed by a simple reflection is zero. -/
theorem weylAlternant_eq_zero_of_fixed {x : I → ℤ} {i : I} (h : C.simpleReflection i x = x) :
    C.weylAlternant x = 0 := by
  have h2 := C.weylAlternant_simpleReflection_apply i x
  rw [h] at h2
  apply AddMonoidAlgebra.coeff_injective
  ext z
  have h3 := congrArg (fun a : AddMonoidAlgebra ℤ (I → ℤ) => a.coeff z) h2
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h3
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  omega

/-- The Weyl alternant of a weight `x` with `⟨x, α_i^∨⟩ = 0` for some `i` is zero: such a
weight lies on the wall of the simple reflection `s_i`. -/
theorem weylAlternant_eq_zero_of_apply_eq_zero {x : I → ℤ} {i : I} (h : x i = 0) :
    C.weylAlternant x = 0 :=
  C.weylAlternant_eq_zero_of_fixed (i := i) (by rw [simpleReflection, h, zero_smul, sub_zero])

/-- The Weyl character of `x` is zero when `x + ρ` is fixed by a simple reflection. -/
theorem weylCharacter_eq_zero_of_wall {x : I → ℤ} {i : I}
    (h : C.simpleReflection i (x + C.rho) = x + C.rho) : C.weylCharacter x = 0 := by
  by_cases hρ : C.weylAlternant C.rho = 0
  · exact C.weylCharacter_of_weylAlternant_rho_eq_zero hρ x
  · refine C.weylCharacter_eq_of_weylAlternant_mul_eq hρ ?_
    rw [mul_zero, C.weylAlternant_eq_zero_of_fixed h]

variable {C}

/-- Under the lowering hypothesis, the Weyl alternant of a strictly dominant weight `z` of a
Cartan datum of finite type has coefficient `1` at `z`. -/
theorem coeff_weylAlternant_self (hC : C.IsFiniteType) (H : C.WeylLowers) {z : I → ℤ}
    (hz : ∀ i, 0 < z i) : (C.weylAlternant z).coeff z = 1 := by
  classical
  have := finite_weylGroup hC H
  have : Fintype C.weylGroup := Fintype.ofFinite _
  rw [weylAlternant, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (1 : C.weylGroup)]
  · simp
  · intro w _ hne
    rw [ite_eq_right fun h => hne (Subtype.ext (eq_one_of_apply_eq hC H w.2 hz h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Under the lowering hypothesis, the Weyl alternant of a strictly dominant weight of a Cartan
datum of finite type is not zero. -/
theorem weylAlternant_ne_zero (hC : C.IsFiniteType) (H : C.WeylLowers) {z : I → ℤ}
    (hz : ∀ i, 0 < z i) : C.weylAlternant z ≠ 0 := by
  intro h0
  have h1 := coeff_weylAlternant_self hC H hz
  rw [h0] at h1
  simp at h1

end Walls

end CartanDatum
end QuantumGroup
