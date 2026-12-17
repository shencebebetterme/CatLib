/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:23:57 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicIntegerCriterion
public import Nyll.ClassFieldTheory.KroneckerWeber.Final

/-! # Cyclotomic integer recognition by Kronecker–Weber -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- Kronecker–Weber for actual subfields of the complex numbers. Normality
identifies the range of the cyclotomic embedding with the specified subfield. -/
theorem rationalKroneckerWeber : RationalKroneckerWeber := by
  intro K _ ab
  let : IsAbelianGalois ℚ K := ab
  let : NumberField K := {}
  let n := KroneckerWeber.kroneckerWeberConductorCandidate (L := K)
  have pos : 0 < n := KroneckerWeber.kroneckerWeberConductorCandidate_pos (L := K)
  let f := KroneckerWeber.kroneckerWeberCyclotomicEmbedding (L := K)
  let : NeZero n := ⟨pos.ne'⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have root : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp _ pos.ne'
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := by
    change IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic ((root.isIntegral pos).tower_top (A := ℚ)).isAlgebraic]
    exact root.adjoin_isCyclotomicExtension ℚ
  let : NeZero (n : ℚ) := ⟨by exact_mod_cast pos.ne'⟩
  let e := IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) ℚ⟮ζ⟯
  let g := e.toAlgHom.comp f
  let h := ℚ⟮ζ⟯.val.comp g
  refine ⟨n,ζ,pos,root,?_⟩
  rw [←h.fieldRange_of_normal]
  rintro x ⟨a,rfl⟩
  exact (g a).property

/-- The norm and the abelianity of the ratio field characterize cyclotomic
integrality of a quotient of d-numbers (Dong–Palcoux–Plessis, Lemma 2.6). -/
theorem isCyclotomicInteger_div_iff {u v : ℂ} (hu : IsDNumber u) (hv : IsDNumber v) :
    IsCyclotomicInteger (u/v) ↔
      (∃ k : ℤ, (k : ℚ) = Algebra.norm ℚ (AdjoinSimple.gen ℚ (u/v))) ∧ IsAbelianGalois ℚ ℚ⟮u/v⟯ :=
  isCyclotomicInteger_div_iff_norm_and_abelian rationalKroneckerWeber hu hv

end CatLib
