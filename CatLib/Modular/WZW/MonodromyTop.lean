module

public import CatLib.Modular.WZW.HighestProjection
public import CatLib.Modular.WZW.LongestSwap
public import CatLib.Modular.WZW.WeightCharacter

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

theorem Weight.proj_monodromy [Simple X] {x : X.obj.V} {y : Y.obj.V}
    (hx : GradedHighest a.val X x) {b : Fin t.rank → ℤ} (hy : Y.p.proj b y = y) :
    (X.p.proj a.degree).rTensor Y.obj.V (longestMonodromy hX hY (x ⊗ₜ[ℂ] y)) =
      t.cartanPhase k a.degree b ^ 2 • (x ⊗ₜ[ℂ] y) := by
  rw [longestMonodromy, LinearEquiv.trans_apply, longestSwap_highest hX hY a hx hy,
    map_smul, map_smul, longestSwap, LinearEquiv.trans_apply, cartanSwap_proj_right,
    a.proj_longestFactors hx hX hY, LinearMap.lTensor_tmul,
    show X.p.proj a.degree x = x from hx.proj, cartanSwap_of_proj hy hx.proj, smul_smul,
    t.cartanPhase_symm k b, sq]
  rfl

theorem Weight.phase_eq_pivot_cartan (b : Fin t.rank → ℤ) :
    t.phase k a (t.dynkinCoordinates.symm b) =
      t.cartanPhase k a.degree b ^ 2 * t.pivotPhase k b := by
  rw [DynkinType.phase, a.shifted_eq, cartanPhase, sq, pivotPhase, ← Complex.exp_add,
    ← Complex.exp_add]
  change Complex.exp ((t.levelForm.form (a.vector.val + t.weylVector.val)
    (t.dynkinCoordinates.symm b) / t.shiftedLevel k : ℝ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [map_add, LinearMap.add_apply]
  unfold Weight.vector Weight.degree
  congr 1
  push_cast
  ring

end CatLib.WZW
