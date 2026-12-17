/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:45:17 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TwoPrimeSimples
public import CatLib.FusionCategory.SuperWitt.CenterTransfer

/-! # Squared simple dimensions in weakly integral braided categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The square of the ribbon divisibility relation has integral numerator and
denominator for the positive ribbon structure. -/
theorem simple_square_dvd_square {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {N d : ℕ} (size : fusionGlobalFPDim (C := C) ℂ = N) (i : SimpleClass C)
    (dim : fusionFPDim ℂ i.rep ^ 2 = d) : d ∣ N ^ 2 := by
  let := SimpleClass.fintype ℂ C
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨N, by rw [size,Int.cast_natCast]⟩
  obtain ⟨r,positive⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak)
  have eq : ∑ j, ribbonSimpleDimensionOver ℂ r j ^ 2 = (N : ℂ) := by
    have e := fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))
    simp only [Equiv.refl_apply] at e
    calc
      _ = ∑ j : SimpleClass C, (fusionFPDim ℂ j.rep : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (positive j)
      _ = (N : ℂ) := by exact_mod_cast e.symm.trans size
  have pos := pow_pos (fusionFPDim_rep_pos ℂ i) 2
  rw [dim] at pos
  apply dvd_of_integral_natCast_div (K := ℂ) (by exact_mod_cast pos.ne')
  have h := (ribbonDimension_div_simple ℂ r i.rep).pow 2
  rw [eq,div_pow,positive.dimension,← Complex.ofReal_pow,dim,Complex.ofReal_natCast,← Nat.cast_pow] at h
  exact h

/-- The same result over an algebraically closed field of characteristic zero. -/
theorem simple_square_dvd_square_over {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]
    {N d : ℕ} (size : fusionGlobalFPDim (C := C) k = N) (i : SimpleClass C)
    (dim : fusionFPDim k i.rep ^ 2 = d) : d ∣ N ^ 2 := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  exact simple_square_dvd_square (r.globalFPDim.symm.trans size) (r.labels i)
    (by rw [← r.fpDim,dim])

end CatLib
