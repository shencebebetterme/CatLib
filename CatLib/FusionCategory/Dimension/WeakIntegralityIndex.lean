/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:13:45 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Weak integrality under rational changes in global dimension

The global Frobenius–Perron dimension is a sum of squares of algebraic
integers. Thus a rational global dimension is already integral. In particular,
weak integrality is preserved and reflected by multiplication by a nonzero
rational index, as in Cui–Galindo–Plavnik–Wang, *On Gauging Symmetry of
Modular Categories*, Theorem 2(3).
-/

@[expose] public section
namespace CatLib
open CategoryTheory

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The global dimension `FPdim(C) = ∑ i, FPdim(i) ^ 2` is an algebraic integer. -/
theorem fusionGlobalFPDim_isIntegral : IsIntegral ℤ (fusionGlobalFPDim (C := C) k) := by
  let := SimpleClass.fintype k C
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  exact IsIntegral.sum _ fun i _ => (fusionFPDim_isIntegral k i.rep).pow 2

/-- Over an algebraically closed field, weak integrality is equivalent to
the rationality of `FPdim(C)`. -/
theorem rational_globalFPDim_iff_over :
    (∃ q : ℚ, fusionGlobalFPDim (C := C) k = q) ↔ IsWeaklyIntegralFusion (C := C) k := by
  constructor
  · rintro ⟨q, h⟩
    have hi := fusionGlobalFPDim_isIntegral (C := C) k
    rw [h] at hi
    have hq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using hi)
    obtain ⟨n, en⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨n, by rw [h, ← en]; simp⟩
  · rintro ⟨n, h⟩
    exact ⟨n, by simp [h]⟩

/-- Categories with `FPdim(D) = r * FPdim(C)` for a nonzero rational
number `r` are weakly integral simultaneously. -/
theorem weaklyIntegral_iff_of_rational_index {D : Type*} [Category* D] [FusionCategory k D]
    {r : ℚ} (hr : r ≠ 0) (e : fusionGlobalFPDim (C := D) k = r * fusionGlobalFPDim (C := C) k) :
    IsWeaklyIntegralFusion (C := D) k ↔ IsWeaklyIntegralFusion (C := C) k := by
  rw [← rational_globalFPDim_iff_over, ← rational_globalFPDim_iff_over]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q / r, by rw [Rat.cast_div, eq_div_iff (by exact_mod_cast hr), mul_comm, ← e, hq]⟩
  · rintro ⟨q, hq⟩
    exact ⟨r * q, by rw [Rat.cast_mul, e, hq]⟩

end CatLib
