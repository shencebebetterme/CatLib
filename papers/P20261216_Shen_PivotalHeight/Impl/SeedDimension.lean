/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Symplectic
public import CatLib.FusionCategory.Grading.UniversalIndex
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Witt.Uniqueness

/-! # Bounding the universal grading group for the symplectic example

The dimension root in the Lin–Wang–Zheng model has a simple complementary
factor in the ring of algebraic integers. Multiplying by this factor gives
a power of two. This avoids needing the rank of a realization of their
model as a Drinfeld center. -/

@[expose] public section
noncomputable section
namespace CatLib.LinWangZheng
open CategoryTheory MonoidalCategory FusionCenter Witt WZW.SymplecticFour
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

private theorem complement_integral : IsIntegral ℤ (2 - x) := by
  have int : IsIntegral ℤ (2 : ℝ) := by exact_mod_cast isIntegral_natCast (R := ℤ) (B := ℝ) 2
  refine int.sub (IsIntegral.of_pow (by decide : 0 < 2) ?_)
  rw [x_sq]
  exact int.add (IsIntegral.of_pow (by decide : 0 < 2) (by rw [y_sq]; exact int))

/-- The two radical identities give an algebraic integer complementary
to the computed dimension root of `W(sp₆,4)`. -/
theorem root_complement : globalRoot * (2 - x) = 16 := by
  rw [globalRoot]
  linear_combination -8 * (2 + y) * x_sq - 8 * y_sq

private theorem local_dimension (X : Model ℂ) (A : X.C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) :
    fusionGlobalFPDim (C := (WZW.localModel X.nd A h).C) ℂ =
      fusionGlobalFPDim (C := X.C) ℂ / fusionFPDim ℂ A ^ 2 := by
  let := h.1.1
  exact LocalModules.globalFPDim ℂ A h X.nd

/-- The local extension divides the global dimension by four. -/
theorem E_complement : fusionGlobalFPDim (C := E.C) ℂ * (2 - x) ^ 2 = 2 ^ 6 := by
  let := regular
  have e : fusionGlobalFPDim (C := E.C) ℂ =
      fusionGlobalFPDim (C := S) ℂ / fusionFPDim ℂ T ^ 2 :=
    local_dimension ambient T regular_etale
  rw [e, S_globalFPDim, regular_fpDim (Iso.refl T), div_mul_eq_mul_div, ← mul_pow,
    root_complement]
  norm_num

/-- Scalar changes and reversing the braiding do not change the FP
dimension. The four factors of the obstruction model therefore give
the fourth power of the dimension of the local extension. -/
theorem exampleModel_globalFPDim (X : Model ℂ) (σ : ℂ ≃+* ℂ) :
    fusionGlobalFPDim (C := (exampleModel X σ).C) ℂ =
      fusionGlobalFPDim (C := X.C) ℂ ^ 4 := by
  have conj : fusionGlobalFPDim (C := (X.conjugate σ).C) ℂ = fusionGlobalFPDim (C := X.C) ℂ :=
    conjugate_globalFPDim (C := X.C) σ
  have rev : fusionGlobalFPDim (C := X.reverse.C) ℂ = fusionGlobalFPDim (C := X.C) ℂ := rfl
  let Y := X.conjugate σ
  rw [← (((Y.tensor Y).tensor Y).tensorProduct X.reverse).globalFPDim,
    ← ((Y.tensor Y).tensorProduct Y).globalFPDim, ← (Y.tensorProduct Y).globalFPDim, rev]
  dsimp only [Y]
  rw [conj]
  ring

theorem D_complement (σ : ℂ ≃+* ℂ) :
    fusionGlobalFPDim (C := (D σ).C) ℂ * (2 - x) ^ 8 = 2 ^ 24 := by
  rw [D, exampleModel_globalFPDim, show 8 = 2 * 4 from rfl, pow_mul (2 - x),
    ← mul_pow, E_complement, ← pow_mul]

variable {σ : ℂ ≃+* ℂ} {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

/-- The square of the universal grading group order divides `2^24` for
every realization of the symplectic example as a center. -/
theorem grading_square_dvd (e : CenterEquivalence C (D σ)) :
    Nat.card (semisimpleUniversalGradingGroup ℂ C) ^ 2 ∣ 2 ^ 24 := by
  let := FusionCategory.center ℂ C
  let := reverseBraiding (Center C)
  have dim := fusionGlobalFPDim_equivalence ℂ e.equiv
  rw [globalFPDim_center_of_fusion] at dim
  apply universalCard_pow_dvd_of_integral_multiple ℂ C (complement_integral.pow 8)
  rw [dim, D_complement]
  norm_num

/-- Triviality of the central invertibles descends through the linear
braided equivalence. -/
theorem center_invertible (hs : σ Ising.ζ = Ising.ζ ^ 3) (e : CenterEquivalence C (D σ))
    (Z : Center C) (hZ : IsTensorInvertible Z) : Nonempty (Z ≅ 𝟙_ (Center C)) := by
  let := reverseBraiding (Center C)
  let F := e.equiv.functor
  obtain ⟨t⟩ := (D_charge hs).invertible (F.obj Z) (hZ.map F)
  exact ⟨F.preimageIso (t ≪≫ Functor.Monoidal.εIso F)⟩

end CatLib.LinWangZheng
