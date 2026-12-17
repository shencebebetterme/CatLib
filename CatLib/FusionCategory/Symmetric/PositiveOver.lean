/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:45:38 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PowerVanishing
public import CatLib.FusionCategory.Symmetric.IntegerSpherical

/-! # Positive symmetric dimensions over a characteristic-zero field

Natural numbers compare dimensions in the ground field with real
Frobenius–Perron dimensions without choosing an embedding into ℂ.
-/

@[expose] public section
namespace CatLib
open CategoryTheory FusionCenter Limits

/-- The symmetric dimension of each simple belongs to ℕ. For a simple
it is automatically nonzero. -/
def IsPositiveSymmetricOver (k : Type*) [Field k] (C : Type*) [Category* C]
    [FusionCategory k C] [SymmetricCategory C] : Prop :=
  ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d

namespace IsPositiveSymmetricOver
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C] (pos : IsPositiveSymmetricOver k C)
include pos

theorem dimensions (X : C) :
    ∃ d : ℕ, symmetricDimension k X = d ∧ fusionFPDim k X = d := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  choose d hd using pos
  let p := (symmetricRibbon C).toBraidingTwist.toPivotal
  have e (i : SimpleClass C) : pivotalDimension k p i.rep = ((d i : ℤ) : k) := by
    rw [Int.cast_natCast]
    exact hd i
  have dim (i : SimpleClass C) : fusionFPDim k i.rep = d i := by
    simpa using fpDim_eq_abs_of_integer_spherical k p (fun j => (d j : ℤ)) e
      (symmetricRibbon C).isSpherical i
  refine ⟨∑ i, Module.finrank k (i.rep ⟶ X) * d i, ?_, ?_⟩
  · rw [symmetricDimension, pivotalDimension_sum_simples]
    unfold symmetricDimension at hd
    simp [hd]
  · rw [fusionFPDim_sum_simples]
    simp [dim]

theorem dim_ne_zero (X : C) (hx : ¬ IsZero X) : symmetricDimension k X ≠ 0 :=
  fun e => hx (isZero_of_symmetricDimension_eq_zero k pos X e)

theorem exists_dim_pos (X : C) (hx : ¬ IsZero X) :
    ∃ d : ℕ, 0 < d ∧ symmetricDimension k X = d ∧ fusionFPDim k X = d := by
  obtain ⟨d,hd,fp⟩ := pos.dimensions X
  refine ⟨d, Nat.pos_of_ne_zero ?_, hd, fp⟩
  exact fun e => pos.dim_ne_zero X hx (by rw [hd,e,Nat.cast_zero])

theorem antisymmetrizer_eq_zero (X : C) {d n : ℕ}
    (hd : symmetricDimension k X = d) (hn : d < n) : antisymmetrizer k X n = 0 :=
  antisymmetrizer_eq_zero_of_positive k (isZero_of_symmetricDimension_eq_zero k pos) X hd hn
/-- Every symmetric power of a nonzero object survives. -/
theorem symmetrizer_ne_zero (X : C) (hx : ¬ IsZero X) (n : ℕ) :
    symmetrizer k X n ≠ 0 := by
  obtain ⟨d, hd, e,_⟩ := pos.exists_dim_pos X hx
  intro hz
  have tr := trace_symmetrizer k X n
  rw [hz, map_zero, e, Ring.multichoose_eq, ← Nat.cast_add, ← Nat.cast_one (R := k),
    ← Nat.cast_sub (by omega : 1 ≤ d + n), Ring.choose_natCast] at tr
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ d + n - 1)).ne') tr.symm


end IsPositiveSymmetricOver

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

theorem IsPositiveSymmetric.toOver (h : IsPositiveSymmetric C) : IsPositiveSymmetricOver ℂ C :=
  fun i => (h.exists_dim_pos i.rep (Simple.not_isZero _)).imp fun _ e => e.2

theorem IsPositiveSymmetricOver.toComplex (h : IsPositiveSymmetricOver ℂ C) :
    IsPositiveSymmetric C := by
  intro i
  obtain ⟨d,hd,fp⟩ := h.dimensions i.rep
  rw [fp, Complex.ofReal_natCast, hd]

end CatLib