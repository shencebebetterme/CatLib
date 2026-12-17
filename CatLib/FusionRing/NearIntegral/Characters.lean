/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:37:52 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Rules
public import CatLib.FusionRing.Analysis.Spectrum
public import CatLib.FusionRing.CharacterOrthogonality

/-! # Characters of a near-integral fusion ring

Dong and Schopieray, arXiv:2407.15955, Proposition 3.3 and Theorem 3.6.
A character differing from the Perron character on exactly one label
detects a maximal-rank fusion subring. The second character is constructed
over ℝ before extending its values to ℂ.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical
open Finset
variable {I A : Type*} [Ring A] [Fintype I] (B : BasedRingData I A)

/-- Multiplicativity on basis pairs suffices even for a noncommutative target. -/
theorem map_mul_of_basis {R : Type*} [Ring R] (f : A →+ R)
    (mul : ∀ i j, f (B.basis i * B.basis j) = f (B.basis i) * f (B.basis j)) (x y : A) :
    f (x * y) = f x * f y := by
  rw [← B.basis.sum_repr x, ← B.basis.sum_repr y]
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_zsmul, mul]

variable (hu : B.IsUnital)
local notation "b" => B.basis
local notation "d" => (fun i => B.fpDim (B.basis i))
local notation "fp" => B.fpDimRingHom hu (B.isTransitive_of_unital hu)

namespace IsNearIntegralAt
variable {B} {ρ : I} (h : B.IsNearIntegralAt ρ)
local notation "κ" => B.nearKappa ρ
local notation "δ" => ((κ : ℝ) - 2 * d ρ)

def modified (B : BasedRingData I A) (ρ : I) : A →+ ℝ where
  toFun x := B.fpDim x + ((B.nearKappa ρ : ℝ) - 2 * B.fpDim (B.basis ρ)) *
    (B.basis.repr x ρ : ℝ)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; ring

theorem modified_basis {i : I} (hi : i ≠ ρ) : modified B ρ (b i) = d i := by
  simp [modified, Finsupp.single_eq_of_ne hi.symm]

theorem modified_exceptional : modified B ρ (b ρ) = (κ : ℝ) - d ρ := by
  simp [modified]
  ring

include h hu in
theorem modified_mul (i j : I) :
    modified B ρ (b i * b j) = modified B ρ (b i) * modified B ρ (b j) := by
  by_cases hi : i = ρ
  · subst i
    by_cases hj : j = ρ
    · subst j
      rw [modified_exceptional]
      change (fp) (b ρ * b ρ) + δ * (κ : ℝ) = _
      rw [map_mul]
      change d ρ * d ρ + δ * (κ : ℝ) = _
      ring
    rw [h.exceptional_mul hj, map_zsmul, zsmul_eq_mul, h.integral_right hu hj,
      modified_basis hj, mul_comm]
  by_cases hj : j = ρ
  · subst j
    rw [h.mul_exceptional hi, map_zsmul, zsmul_eq_mul, h.integral_left hu hi, modified_basis hi]
  rw [modified_basis hi, modified_basis hj]
  change (fp) (b i * b j) + δ * (B.coeff i j ρ : ℝ) = _
  rw [map_mul, h.closed i j hi hj, Int.cast_zero, mul_zero, add_zero]
  rfl

/-- The negative root gives the second real character. -/
def negativeReal (hu : B.IsUnital) (h : B.IsNearIntegralAt ρ) : A →+* ℝ where
  __ := modified B ρ
  map_one' := by
    obtain ⟨u,e⟩ := show ∃ u, B.basis u = 1 from hu
    have ne : u ≠ ρ := fun eq => h.nonunit (eq ▸ e)
    change modified B ρ 1 = 1
    rw [← e, modified_basis ne]
    change (B.fpDimRingHom hu (B.isTransitive_of_unital hu)) (b u) = 1
    rw [e, map_one]
  map_mul' := B.map_mul_of_basis _ (h.modified_mul hu)

def negativeCharacter (hu : B.IsUnital) (h : B.IsNearIntegralAt ρ) : A →+* ℂ :=
  Complex.ofRealHom.comp (h.negativeReal hu)

include h hu

theorem negativeCharacter_basis {i : I} (hi : i ≠ ρ) :
    h.negativeCharacter hu (b i) = (d i : ℂ) :=
  congrArg Complex.ofReal (modified_basis (B := B) hi)

theorem negativeCharacter_exceptional :
    h.negativeCharacter hu (b ρ) = (((κ : ℝ) - d ρ : ℝ) : ℂ) :=
  congrArg Complex.ofReal (modified_exceptional (B := B) (ρ := ρ))

theorem negativeCharacter_negative : (h.negativeCharacter hu (b ρ)).re < 0 := by
  rw [h.negativeCharacter_exceptional hu, Complex.ofReal_re]
  exact sub_neg.mpr (h.kappa_lt hu)

theorem negativeCharacter_ne :
    h.negativeCharacter hu (b ρ) ≠ (d ρ : ℂ) := by
  intro e
  have n := h.negativeCharacter_negative hu
  rw [e, Complex.ofReal_re] at n
  exact (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) ρ).not_gt n

/-- Every character nonzero on ρ restricts to the dimension on the complement. -/
theorem character_basis (χ : A →+* ℂ) (nz : χ (b ρ) ≠ 0) {i : I} (hi : i ≠ ρ) :
    χ (b i) = (d i : ℂ) := by
  apply mul_right_cancel₀ nz
  rw [← map_mul, h.mul_exceptional hi, map_zsmul, zsmul_eq_mul,
    ← h.integral_left hu hi, Complex.ofReal_intCast]

/-- Proposition 3.3. There are precisely two characters nonzero on ρ. -/
theorem character_ne_zero_iff (χ : A →+* ℂ) :
    χ (b ρ) ≠ 0 ↔ χ = Complex.ofRealHom.comp (fp) ∨ χ = h.negativeCharacter hu := by
  let φ := Complex.ofRealHom.comp (fp)
  let ψ := h.negativeCharacter hu
  have nz : φ (b ρ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) ρ).ne'
  constructor
  · intro hχ
    by_cases eq : χ = φ
    · exact Or.inl eq
    right
    have ne : ψ ≠ φ := fun e => h.negativeCharacter_ne hu (DFunLike.congr_fun e (b ρ))
    have agree {i : I} (hi : i ≠ ρ) : χ (b i) = ψ (b i) :=
      (h.character_basis hu χ hχ hi).trans (h.negativeCharacter_basis hu hi).symm
    have z := sub_eq_zero.mpr ((B.character_orthogonality χ φ eq).trans
      (B.character_orthogonality ψ φ ne).symm)
    rw [← sum_sub_distrib, sum_eq_single ρ] at z
    · rw [sub_eq_zero, h.selfDual] at z
      have all : χ.toIntLinearMap = ψ.toIntLinearMap := by
        apply (b).ext
        intro i
        by_cases hi : i = ρ
        · subst i
          exact mul_right_cancel₀ nz z
        exact agree hi
      exact RingHom.ext fun x => DFunLike.congr_fun all x
    · intro i _ hi
      rw [agree hi, sub_self]
    · simp
  · rintro (rfl|rfl)
    · exact nz
    · intro z
      have neg := h.negativeCharacter_negative hu
      rw [z, Complex.zero_re] at neg
      exact lt_irrefl _ neg

end IsNearIntegralAt

include hu in
/-- Theorem 3.6, with the exceptional label specified on both sides. -/
theorem isNearIntegralAt_iff (ρ : I) :
    B.IsNearIntegralAt ρ ↔ ∃ χ : A →+* ℂ,
      χ (b ρ) ≠ (d ρ : ℂ) ∧ ∀ i, i ≠ ρ → χ (b i) = (d i : ℂ) := by
  constructor
  · intro h
    exact ⟨h.negativeCharacter hu, h.negativeCharacter_ne hu, fun _ => h.negativeCharacter_basis hu⟩
  rintro ⟨χ, ne, eq⟩
  let φ := Complex.ofRealHom.comp (fp)
  change χ (b ρ) ≠ φ (b ρ) at ne
  refine ⟨fun e => ne (by rw [e, map_one, map_one]), ?_, ?_⟩
  · by_contra dual
    apply ne
    have v := eq _ dual
    simp only [B.character_star hu, B.fpDim_dual] at v
    apply star_injective
    exact v.trans (by change _ = star (d ρ : ℂ); simp)
  intro i j hi hj
  have e : χ (b i) * χ (b j) = φ (b i) * φ (b j) :=
    congrArg₂ (· * ·) (eq i hi) (eq j hj)
  rw [B.character_mul_basis χ, B.character_mul_basis φ] at e
  have z : (∑ l, ((B.coeff i j l : ℂ) * χ (b l) - (B.coeff i j l : ℂ) * φ (b l))) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact e
  rw [sum_eq_single ρ, ← mul_sub] at z
  · exact_mod_cast (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
  · intro l _ hl
    exact sub_eq_zero.mpr (congrArg ((B.coeff i j l : ℂ) * ·) (eq l hl))
  · simp

end CatLib.BasedRingData
