/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:54:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Quartic
public import CatLib.Classification.RankFive.QuarticFourier

/-! # The quartic obstruction with the intrinsic conductor estimate -/

@[expose] public section
namespace CatLib.RankFive.OrdinaryMatrix
open CategoryTheory IntrinsicSphericalization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The dimension field cannot be quartic when its orbit has size four
and the other row is fixed. The Fourier estimate follows from the
intrinsic conductor of the sphericalization. -/
theorem no_quartic {m : DescentMatrix} (M : OrdinaryMatrix m)
    (fixed : ∀ σ, m.π σ 4 = 4)
    (full : ∀ i, i ≠ 4 → ∃ σ, m.π σ 0 = i)
    (K : m.K = dimensionField C)
    (vac : m.x 0 = (fusionGlobalFPDim (C := C) ℂ)⁻¹)
    (deg : Module.finrank ℚ m.K = 4) : False := by
  apply M.no_four_orbit fixed full
  intro σ hs
  rw [K] at deg
  have hD : (m.x 0 : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ)⁻¹ := by
    rw [vac,Complex.ofReal_inv]
  have ne : σ (σ (fusionGlobalFPDim (C := C) ℂ : ℂ)⁻¹) ≠ (fusionGlobalFPDim (C := C) ℂ : ℂ)⁻¹ := by
    rw [← hD,m.xaction,m.xaction]
    exact Complex.ofReal_injective.ne (m.xmin _ hs).ne'
  simpa only [← hD, pow_succ, pow_zero, one_mul, m.xaction, map_mul, map_one,
    Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Complex.ofReal_re] using
    quartic_fourier_bound (C := C) σ deg ne

end CatLib.RankFive.OrdinaryMatrix
