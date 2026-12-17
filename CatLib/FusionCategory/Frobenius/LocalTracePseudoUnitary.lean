/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:24:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ModuleCategory
public import CatLib.FusionCategory.GoodReduction.Dimension

/-! # Module squared norms in the pseudo-unitary case

Burciu–Palcoux 2612.01644v2, §9.3, equation (9.5). In the parity corner
the norms are squares of norms. Positivity in the original linking
category determines the sign after taking the square root.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ModuleLink
open CategoryTheory MonoidalCategory BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C M A : Type*} [Category* C] [Category* M] [Category* A]
    [FusionCategory ℂ C] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [MultifusionCategory ℂ A] {U V : A} [Simple U] [Simple V]
    {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    (L : ModuleLink C M u v) [FiniteAbelianCategory ℂ M]

/-- Equation (9.5) for any realization of (9.4), without divisibility
as an input. -/
theorem squaredNorm_of_corner {d : M → ℝ} (corner : L.HasGradedCorner d)
    (pu : IsPseudoUnitary C) (J : M) [Simple J] :
    L.squaredNorm J = ((d J ^ 2 : ℝ) : ℂ) := by
  obtain ⟨B, c, f, a, γ, s, t, dim, fp, odd⟩ := corner
  obtain ⟨Y, y, b, deg, norm, eq⟩ := odd J
  obtain ⟨r, hr, er⟩ := (L.squaredNorm_positive_integral J).1
  have pb := pseudoUnitary_of_corner γ (faithful_of_odd γ Y deg) pu s t dim fp
  rw [squaredNorm_eq_fpDim_sq pb b, eq, er, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at norm
  have e := Complex.ofReal_injective norm
  rw [er, show r = d J ^ 2 by nlinarith [sq_nonneg (d J)]]

end CatLib.Frobenius.ModuleLink
