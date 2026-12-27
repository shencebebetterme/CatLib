/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TensorCat/ModularLift.lean.
-/
module
public import CatLib.Modular.CongruenceDescent

public import CatLib.Modular.Data.Congruence
public import CatLib.Modular.Group.LinearLift

/-! # Scalars and fields of definition of linear lifts -/

public section
open Matrix
open scoped MatrixGroups

namespace ModularData

/-- Let `A`, `B` be square matrices over a field with `(A B)³ = τp • A²` and `A⁴ = D² • 1`, where
`D ≠ 0`.  If a homomorphism from `SL(2, ℤ)` to the invertible matrices sends
`S = !![0, -1; 1, 0]` to `x • A` and `T = !![1, 1; 0, 1]` to `y • B`, then `x⁴ D² = 1` and
`x y³ τp = 1`. -/
theorem scalar_relations_of_lift {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Field k] {A B : Matrix n n k} {D τp : k}
    (hAB : (A * B) ^ 3 = τp • A ^ 2) (hA4 : A ^ 4 = D ^ 2 • (1 : Matrix n n k))
    (hD : D ≠ 0) (ρ : SL(2, ℤ) →* GL n k) {x y : k}
    (hS : (ρ ModularGroup.S : Matrix n n k) = x • A)
    (hT : (ρ ModularGroup.T : Matrix n n k) = y • B) :
    x ^ 4 * D ^ 2 = 1 ∧ x * y ^ 3 * τp = 1 := by
  obtain ⟨h₁, h₂⟩ := CatLib.ModularGroupPresentation.map_relations ρ
  have h₁' : ((ρ ModularGroup.S : Matrix n n k) * (ρ ModularGroup.T : Matrix n n k)) ^ 3
      = (ρ ModularGroup.S : Matrix n n k) ^ 2 := by
    have := congrArg Units.val h₁
    simpa only [Units.val_pow_eq_pow_val, Units.val_mul] using this
  have h₂' : (ρ ModularGroup.S : Matrix n n k) ^ 4 = 1 := by
    have := congrArg Units.val h₂
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this
  rw [hS, hT] at h₁'
  rw [hS] at h₂'
  obtain ⟨i⟩ := ‹Nonempty n›
  have hx4 : x ^ 4 * D ^ 2 = 1 := by
    rw [smul_pow, hA4, smul_smul] at h₂'
    have := congrFun (congrFun h₂' i) i
    simpa using this
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hx4
  have hA22 : A ^ 2 * A ^ 2 = D ^ 2 • (1 : Matrix n n k) := by
    rw [← pow_add, hA4]
  have hrel : (x * y) ^ 3 * τp = x ^ 2 := by
    have h3 : ((x * y) ^ 3 * τp) • A ^ 2 = x ^ 2 • A ^ 2 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, hAB, smul_smul, smul_pow] at h₁'
      exact h₁'
    have h4 := congrArg (· * A ^ 2) h3
    simp only [Matrix.smul_mul, hA22, smul_smul] at h4
    have h5 := congrFun (congrFun h4 i) i
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h5
    exact mul_right_cancel₀ (pow_ne_zero 2 hD) h5
  refine ⟨hx4, ?_⟩
  have : x ^ 2 * (x * y ^ 3 * τp) = x ^ 2 * 1 := by
    rw [mul_one]
    calc x ^ 2 * (x * y ^ 3 * τp) = (x * y) ^ 3 * τp := by ring
      _ = x ^ 2 := hrel
  exact mul_left_cancel₀ (pow_ne_zero 2 hx) this

/-- Let `A`, `B` be square matrices over a field with `(A B)³ = τp • A²` and `A⁴ = D² • 1`, where
`τp τm = D ≠ 0`.  If a homomorphism from `SL(2, ℤ)` to the invertible matrices sends
`S = !![0, -1; 1, 0]` to `x • A` and `T = !![1, 1; 0, 1]` to `y • B`, then
`y ^ 12 = (τm / τp) ^ 2`. -/
theorem scalar_pow_twelve_of_lift {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Field k] {A B : Matrix n n k} {D τp τm : k}
    (hAB : (A * B) ^ 3 = τp • A ^ 2) (hA4 : A ^ 4 = D ^ 2 • (1 : Matrix n n k))
    (hτ : τp * τm = D) (hD : D ≠ 0) (ρ : SL(2, ℤ) →* GL n k) {x y : k}
    (hS : (ρ ModularGroup.S : Matrix n n k) = x • A)
    (hT : (ρ ModularGroup.T : Matrix n n k) = y • B) :
    y ^ 12 = (τm / τp) ^ 2 := by
  obtain ⟨hx4, hy3⟩ := scalar_relations_of_lift hAB hA4 hD ρ hS hT
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hx4
  have hτp : τp ≠ 0 := by
    rintro rfl
    exact hD (by rw [← hτ, zero_mul])
  have h12 : x ^ 4 * y ^ 12 * τp ^ 4 = 1 := by
    have := congrArg (· ^ 4) hy3
    simp only [one_pow] at this
    rw [← this]; ring
  have hD2 : D ^ 2 = τp ^ 2 * τm ^ 2 := by rw [← hτ]; ring
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hτp)]
  have hx4' : x ^ 4 * (τp ^ 2 * τm ^ 2) = 1 := by rw [← hD2]; exact hx4
  have : x ^ 4 * (y ^ 12 * τp ^ 2) * τp ^ 2 = x ^ 4 * τm ^ 2 * τp ^ 2 := by
    calc x ^ 4 * (y ^ 12 * τp ^ 2) * τp ^ 2 = x ^ 4 * y ^ 12 * τp ^ 4 := by ring
      _ = 1 := h12
      _ = x ^ 4 * (τp ^ 2 * τm ^ 2) := hx4'.symm
      _ = x ^ 4 * τm ^ 2 * τp ^ 2 := by ring
  have h6 := mul_right_cancel₀ (pow_ne_zero 2 hτp) this
  exact mul_left_cancel₀ (pow_ne_zero 4 hx) h6

/-- The field of all matrix entries is determined on the generators. -/
theorem linearLift_mem_subfield {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (ρ : SL(2, ℤ) →* GL ι k) (F : Subfield k)
    (s : ∀ i j, ρ ModularGroup.S i j ∈ F) (t : ∀ i j, ρ ModularGroup.T i j ∈ F)
    (g : SL(2, ℤ)) : ∀ i j, ρ g i j ∈ F := by
  apply (gl_mem_range_map_iff _).mp
  exact ModularGroup.mem_of_generators
    ((GeneralLinearGroup.map (n := ι) F.subtype).range.comap ρ)
    ((gl_mem_range_map_iff _).mpr s) ((gl_mem_range_map_iff _).mpr t) g

open CatLib.CongruenceProjection

/-- Descend the source and the coefficient field at once. The model with
these matrix entries is unique, even before quotienting by conjugation. -/
theorem existsUnique_congruence_model {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (ρ : SL(2, ℤ) →* GL ι k) {N : ℕ} [NeZero N] (kernel : CongruenceSubgroup.Gamma N ≤ ρ.ker)
    (F : Subfield k) (entries : ∀ g i j, ρ g i j ∈ F) :
    ∃! π : SL(2, ZMod N) →* GL ι F, ∀ g i j, (π (reduction N g) i j : k) = ρ g i j := by
  obtain ⟨q, hq⟩ := exists_congruence_descent ρ kernel
  let e := GeneralLinearGroup.map (n := ι) F.subtype
  have injective : Function.Injective e := by
    intro A B h
    ext i j
    exact congrArg (fun M : GL ι k => M i j) h
  have pre (g : SL(2, ZMod N)) : ∃ A, e A = q g := by
    obtain ⟨g, rfl⟩ := reduction_surjective N g
    rw [hq]
    exact (gl_mem_range_map_iff _).mpr (entries g)
  choose f hf using pre
  let π := MonoidHom.mk' f fun a b => injective (by rw [map_mul, hf, hf, hf, map_mul])
  have spec (g : SL(2, ℤ)) (i j : ι) : (π (reduction N g) i j : k) = ρ g i j :=
    congrArg (fun M : GL ι k => M i j) ((hf _).trans (hq g))
  refine ⟨π, spec, ?_⟩
  intro π' h
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := reduction_surjective N x
  ext i j
  exact (h g i j).trans (spec g i j).symm

end ModularData
