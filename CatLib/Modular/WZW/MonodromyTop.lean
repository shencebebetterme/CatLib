/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:27:39 +08:00
-/
module

public import CatLib.Modular.WZW.HighestProjection
public import CatLib.Modular.WZW.LongestSwap
public import CatLib.Modular.WZW.ProbeValue

/-! # Highest component of the WZW double crossing

On a tensor with highest first vector, projection back to its
highest weight retains just the square of the Cartan phase. The
pivot on the other strand shifts that phase by the Weyl vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}
  (a : Weight t k) {X Y : t.WeightModules k}
  (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)

theorem DynkinType.cartanSwap_proj_right (b : Fin t.rank → ℤ) (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    (X.p.proj b).rTensor Y.obj.V (t.cartanSwap k Y X u) =
      t.cartanSwap k Y X ((X.p.proj b).lTensor Y.obj.V u) := by
  suffices e : ((X.p.proj b).rTensor Y.obj.V).comp (t.cartanSwap k Y X).toLinearMap =
      (t.cartanSwap k Y X).toLinearMap.comp ((X.p.proj b).lTensor Y.obj.V) from
    LinearMap.congr_fun e u
  apply (Y.p.basis.tensorProduct X.p.basis).ext
  rintro ⟨j,i⟩
  rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, t.cartanSwap_apply, map_smul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, WeightBasis.proj_basis]
  split
  · exact (t.cartanSwap_apply k Y X j i).symm
  · simp

/-- The double crossing on the two specified type-one weight spaces. -/
def DynkinType.longestMonodromy : X.obj.V ⊗[ℂ] Y.obj.V ≃ₗ[ℂ] X.obj.V ⊗[ℂ] Y.obj.V :=
  (DynkinType.longestSwap hX hY).trans (DynkinType.longestSwap hY hX)

open DynkinType

theorem Weight.proj_monodromy_of_maximal {ℓ : ℕ} (u : Weight t ℓ)
    (hm : ∀ i, t.height (X.p.degree i) ≤ t.height u.degree)
    {x : X.obj.V} {y : Y.obj.V}
    (hx : X.p.proj u.degree x = x) {b : Fin t.rank → ℤ} (hy : Y.p.proj b y = y) :
    (X.p.proj u.degree).rTensor Y.obj.V (longestMonodromy hX hY (x ⊗ₜ[ℂ] y)) =
      t.cartanPhase k u.degree b ^ 2 • (x ⊗ₜ[ℂ] y) := by
  have e : longestSwap hX hY (x ⊗ₜ[ℂ] y) = t.cartanPhase k u.degree b • (y ⊗ₜ[ℂ] x) := by
    rw [longestSwap, LinearEquiv.trans_apply, factors,
      u.factorsFrom_maximal hm hX hY hx [] t.longestWord t.longestWord_reduced, cartanSwap_of_proj hx hy]
  rw [longestMonodromy, LinearEquiv.trans_apply, e,
    map_smul, map_smul, longestSwap, LinearEquiv.trans_apply, cartanSwap_proj_right,
    u.proj_longestFactors_of_maximal hm hX hY, LinearMap.lTensor_tmul,
    hx, cartanSwap_of_proj hy hx, smul_smul,
    t.cartanPhase_symm k b, sq]

theorem Weight.probePhase_eq_pivot_cartan {ℓ : ℕ} (u : Weight t ℓ) (k : ℕ) (b : Fin t.rank → ℤ) :
    t.probePhase k u.val (t.dynkinCoordinates.symm b) =
      t.cartanPhase k u.degree b ^ 2 * t.pivotPhase k b := by
  rw [probePhase, show t.shiftWeight u.val = u.shifted by rfl, u.shifted_eq, cartanPhase, sq, pivotPhase, ← Complex.exp_add,
    ← Complex.exp_add]
  change Complex.exp ((t.levelForm.form (u.vector.val + t.weylVector.val)
    (t.dynkinCoordinates.symm b) / t.shiftedLevel k : ℝ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [map_add, LinearMap.add_apply]
  unfold Weight.vector Weight.degree
  congr 1
  push_cast
  ring

theorem Weight.proj_monodromy [Simple X] {x : X.obj.V} {y : Y.obj.V}
    (hx : GradedHighest a.val X x) {b : Fin t.rank → ℤ} (hy : Y.p.proj b y = y) :
    (X.p.proj a.degree).rTensor Y.obj.V (longestMonodromy hX hY (x ⊗ₜ[ℂ] y)) =
      t.cartanPhase k a.degree b ^ 2 • (x ⊗ₜ[ℂ] y) :=
  Weight.proj_monodromy_of_maximal hX hY a
    (a.basis_height_le a.coord_factorial_ne_zero hx) hx.proj hy

theorem Weight.phase_eq_pivot_cartan (b : Fin t.rank → ℤ) :
    t.phase k a (t.dynkinCoordinates.symm b) =
      t.cartanPhase k a.degree b ^ 2 * t.pivotPhase k b :=
  a.probePhase_eq_pivot_cartan k b

end CatLib.WZW
