/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:13:25 +08:00
-/
module

public import CatLib.Modular.ProjectiveActionOver

/-! # Transporting the normalization of a modular action

For the positive twist convention the central scalar is the positive
Gauss sum divided by the chosen normalization of the dual-row matrix.
Rescaling the Gauss sum by the same factor and the global dimension by
its square preserves both modular relations. This is the scalar part of
the local module comparison in Kirillov–Ostrik, Theorem 4.5.
-/

public section
namespace CatLib

/-- Scalar test for the two normalized modular relations. It works over
any field, including when one of the proposed normalizers vanishes. -/
theorem ModularData.normalized_relations_iff {k I : Type*} [Field k] [Fintype I]
    [DecidableEq I] [Nonempty I] {S T : Matrix I I k} {g d : k}
    (hc : (S * T) ^ 3 = g • S ^ 2) (hf : S ^ 4 = d ^ 2 • (1 : Matrix I I k))
    (D ζ : k) :
    let s := D⁻¹ • S
    let t := ζ⁻¹ • T
    ((s * t) ^ 3 = s ^ 2 ∧ s ^ 4 = 1) ↔ g / D / ζ ^ 3 = 1 ∧ (d / D ^ 2) ^ 2 = 1 := by
  intro s t
  have cube : (s * t) ^ 3 = (g / D / ζ ^ 3) • s ^ 2 := by
    dsimp only [s, t]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, hc,
      smul_smul, smul_pow, smul_smul]
    congr 1
    ring
  have four : s ^ 4 = (d / D ^ 2) ^ 2 • (1 : Matrix I I k) := by
    dsimp only [s]
    rw [smul_pow, hf, smul_smul]
    congr 1
    ring
  constructor
  · rintro ⟨h₃, h₄⟩
    have hn : s ^ 2 ≠ 0 := by
      intro he
      rw [show 4 = 2 * 2 by decide, pow_mul, he, zero_pow two_ne_zero] at h₄
      exact zero_ne_one h₄
    exact ⟨smul_left_injective k hn (cube.symm.trans (h₃.trans (one_smul k _).symm)),
      smul_left_injective k one_ne_zero (four.symm.trans (h₄.trans (one_smul k _).symm))⟩
  · rintro ⟨h₃, h₄⟩
    rw [cube, four, h₃, h₄, one_smul, one_smul]
    exact ⟨rfl, rfl⟩

/-- Two pairs of projective generators need not have the same number of
labels. Dividing the cubic coefficient by `a` and the dimension by `a²`
identifies their normalizations by `(D, ζ)` and `(D / a, ζ)`. -/
theorem ModularData.normalized_relations_rescaling_iff {k I J : Type*} [Field k]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    {S T : Matrix I I k} {S' T' : Matrix J J k} {g d g' d' : k}
    (hc : (S * T) ^ 3 = g • S ^ 2) (hf : S ^ 4 = d ^ 2 • (1 : Matrix I I k))
    (hc' : (S' * T') ^ 3 = g' • S' ^ 2) (hf' : S' ^ 4 = d' ^ 2 • (1 : Matrix J J k))
    {a : k} (ha : a ≠ 0) (hd : d' = d / a ^ 2) (hg : g' = g / a) (D ζ : k) :
    let s := D⁻¹ • S
    let t := ζ⁻¹ • T
    let s' := (D / a)⁻¹ • S'
    let t' := ζ⁻¹ • T'
    ((s * t) ^ 3 = s ^ 2 ∧ s ^ 4 = 1) ↔ ((s' * t') ^ 3 = s' ^ 2 ∧ s' ^ 4 = 1) := by
  refine (ModularData.normalized_relations_iff hc hf D ζ).trans
    (Iff.trans ?_ (ModularData.normalized_relations_iff hc' hf' (D / a) ζ).symm)
  rw [hg, hd, div_div_div_cancel_right₀ ha, div_pow D a,
    div_div_div_cancel_right₀ (pow_ne_zero _ ha)]

namespace TensorCategory
open CategoryTheory

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)

include h

/-- With the dual on the first index, the scalar test uses the positive Gauss sum. -/
theorem IsModular.normalized_relations_iff (D ζ : k) :
    let s := D⁻¹ • dualSMatrix k θ
    let t := ζ⁻¹ • twistMatrix k θ
    ((s * t) ^ 3 = s ^ 2 ∧ s ^ 4 = 1) ↔
      gaussSum k θ 1 / D / ζ ^ 3 = 1 ∧ (premodularDim k θ / D ^ 2) ^ 2 = 1 := by
  have := h.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit C k⟩
  exact ModularData.normalized_relations_iff (h.dualSMatrix_mul_twistMatrix_pow_three k)
    (h.dualSMatrix_pow_four k) D ζ

/-- A square root of the global dimension and a compatible cube root of
the central charge give a linear normalization. -/
theorem IsModular.normalized_relations_of_roots {D ζ : k}
    (sq : D ^ 2 = premodularDim k θ) (cube : ζ ^ 3 = gaussSum k θ 1 / D) :
    let s := D⁻¹ • dualSMatrix k θ
    let t := ζ⁻¹ • twistMatrix k θ
    (s * t) ^ 3 = s ^ 2 ∧ s ^ 4 = 1 := by
  have hd := (h.isUnit_premodularDim k).ne_zero
  have hn : D ≠ 0 := fun e => hd (sq.symm.trans (by simp [e]))
  apply (h.normalized_relations_iff k D ζ).mpr
  rw [cube, sq, div_self (div_ne_zero (h.isUnit_gaussSum_one k).ne_zero hn), div_self hd, one_pow]
  exact ⟨rfl, rfl⟩

/-- Rescaling the dimension by the square of the Gauss sum factor keeps
the same twist normalization. No choice of roots is required. -/
theorem IsModular.normalized_relations_of_rescaling
    {E : Type*} [Category* E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E] [Fintype (SimpleClass E)]
    [DecidableEq (SimpleClass E)] {φ : 𝟭 E ≅ 𝟭 E} (h' : IsModular k φ)
    {a : k} (ha : a ≠ 0) (hd : premodularDim k φ = premodularDim k θ / a ^ 2)
    (hg : gaussSum k φ 1 = gaussSum k θ 1 / a) (D ζ : k) :
    let s := D⁻¹ • dualSMatrix k θ
    let t := ζ⁻¹ • twistMatrix k θ
    let s' := (D / a)⁻¹ • dualSMatrix k φ
    let t' := ζ⁻¹ • twistMatrix k φ
    (s * t) ^ 3 = s ^ 2 → s ^ 4 = 1 → (s' * t') ^ 3 = s' ^ 2 ∧ s' ^ 4 = 1 := by
  intro s t s' t' h₃ h₄
  have := h.1.1
  have := h'.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit C k⟩
  have : Nonempty (SimpleClass E) := ⟨SimpleClass.unit E k⟩
  exact (ModularData.normalized_relations_rescaling_iff
    (h.dualSMatrix_mul_twistMatrix_pow_three k) (h.dualSMatrix_pow_four k)
    (h'.dualSMatrix_mul_twistMatrix_pow_three k) (h'.dualSMatrix_pow_four k)
    ha hd hg D ζ).mp ⟨h₃, h₄⟩

end TensorCategory
end CatLib
