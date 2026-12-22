/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:59:17 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import CatLib.Models.SlTwo.Fields.Sine

/-! # Testing membership of a root of unity by complex automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
set_option backward.isDefEq.respectTransparency false

theorem mem_of_fixed_complex (K : IntermediateField ℚ ℂ)
    (ha : K ≤ algebraicClosure ℚ ℂ) {z : ℂ} (hz : z ∈ algebraicClosure ℚ ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ z = z) : z ∈ K := by
  let A := algebraicClosure ℚ ℂ
  let B := IntermediateField.restrict ha
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let t : A := ⟨z,hz⟩
  have fixed (f : A ≃ₐ[B] A) : f t = t := by
    obtain ⟨g,hg⟩ := extend_algebraicNumbers_aut f.toRingEquiv
    apply Subtype.val_injective
    refine (hg t).symm.trans (h g ?_)
    intro x hx
    let y : A := ⟨x,ha hx⟩
    let b : B := ⟨y,(mem_restrict ha y).mpr hx⟩
    exact (hg y).trans (congrArg Subtype.val (f.commutes b))
  obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr fixed
  have he : (b.val.val : ℂ) = z := congrArg Subtype.val hb
  rw [← he]
  exact (mem_restrict ha b.val).mp b.property

namespace WZW
open Real

def zeta (m : ℕ) := Complex.exp (2 * (π : ℂ) * Complex.I / m)

def cyclotomic (m : ℕ) : IntermediateField ℚ ℂ := ℚ⟮zeta m⟯

theorem zeta_algebraic {m : ℕ} (hm : 0 < m) : zeta m ∈ algebraicClosure ℚ ℂ := by
  have h : zeta m ^ m = 1 := (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one
  exact mem_algebraicClosure_iff'.mpr ⟨Polynomial.X^m-Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C 1 hm.ne',by simp [h]⟩

theorem cyclotomic_eq_of_fixed {m : ℕ} (hm : 0 < m)
    (K : IntermediateField ℚ ℂ) (le : K ≤ cyclotomic m)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ (zeta m) = zeta m) :
    K = cyclotomic m := by
  have ha := zeta_algebraic hm
  exact le_antisymm le (adjoin_simple_le_iff.mpr
    (mem_of_fixed_complex K (le.trans (adjoin_simple_le_iff.mpr ha)) ha h))

theorem zeta_alternatives {m : ℕ} (σ : ℂ ≃+* ℂ)
    (fix : ∀ x ∈ SlTwo.realField m, σ x = x) :
    σ (zeta m) = zeta m ∨ σ (zeta m) = (zeta m)⁻¹ := by
  have e : zeta m + (zeta m)⁻¹ = 2 * (cos (2*π/m) : ℂ) := by
    rw [Complex.ofReal_cos,Complex.cos,zeta,← Complex.exp_neg]
    push_cast
    rw [show 2*(π : ℂ)/m*Complex.I = 2*π*Complex.I/m by ring]
    ring
  have h := fix _ (show zeta m + (zeta m)⁻¹ ∈ SlTwo.realField m by
    rw [e]
    exact IntermediateField.mul_mem _ (by norm_num) (mem_adjoin_simple_self ℚ _))
  rw [map_add,map_inv₀] at h
  have nz : zeta m ≠ 0 := Complex.exp_ne_zero _
  have p := (map_ne_zero_iff σ σ.injective).mpr nz
  rw [← sub_eq_zero,← sub_eq_zero (a := σ _) (b := (zeta m)⁻¹),← mul_eq_zero]
  field_simp at h ⊢
  linear_combination h

end WZW
end CatLib
