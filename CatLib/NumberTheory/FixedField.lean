/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:15:42 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings

/-! # Detecting membership in algebraic subfields of the complex numbers -/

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

/-- An algebraic complex number outside a number field is moved by an
automorphism fixing every element of that field. -/
theorem exists_aut_fixing_field_moving {K : IntermediateField ℚ ℂ}
    (inc : K ≤ algebraicClosure ℚ ℂ) {z : ℂ} (hz : z ∈ algebraicClosure ℚ ℂ) (hn : z ∉ K) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x=x) ∧ σ z≠z := by
  by_contra! fixed
  exact hn (mem_of_fixed_complex K inc hz fixed)

end CatLib
