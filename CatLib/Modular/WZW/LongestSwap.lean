/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:14:21 +08:00
-/
module

public import CatLib.Modular.WZW.HighestFactors
public import CatLib.Modular.WZW.RootCrossing
public import CatLib.HopfAlgebra.Quantum.WeylOppositionTensor

/-! # The longest-word crossing on integral weight spaces

For each pair, the operator is an invertible, natural, graded linear
map. At every node where the Weyl word acts by opposition, it also
intertwines all divided powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup QuantumGroup.Lusztig WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} {X Y : t.WeightModules k}
  (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "D" => t.quantumDatum k
local notation "V" => X.obj.V ⊗[ℂ] Y.obj.V

/-- The ordered positive-root factors followed by the Cartan swap. -/
def longestSwap : V ≃ₗ[ℂ] Y.obj.V ⊗[ℂ] X.obj.V :=
  (factors X Y hX hY t.longestWord).trans (t.cartanSwap k X Y)

theorem longestSwap_proj (a : Fin t.rank → ℤ) (z : V) :
    (Y.p.tensor X.p).proj a (longestSwap hX hY z) =
      longestSwap hX hY ((X.p.tensor Y.p).proj a z) := by
  rw [longestSwap, LinearEquiv.trans_apply, LinearEquiv.trans_apply, cartanSwap_proj, factors_proj]

theorem longestSwap_natural {X' Y' : t.WeightModules k}
    (hX' : X'.HasIntegralWeights) (hY' : Y'.HasIntegralWeights) (f : X ⟶ X') (g : Y ⟶ Y') (z : V) :
    TensorProduct.map g.val.hom.hom f.val.hom.hom (longestSwap hX hY z) =
      longestSwap hX' hY' (TensorProduct.map f.val.hom.hom g.val.hom.hom z) := by
  have h := LinearMap.congr_fun (t.cartanFactor_natural k f g)
    (factors X Y hX hY t.longestWord z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, factors_natural hX hY hX' hY' f g] at h
  simp only [longestSwap, LinearEquiv.trans_apply, cartanSwap]
  rw [h]
  exact TensorProduct.map_comm g.val.hom.hom f.val.hom.hom _

private theorem support_of_proj {a : Fin t.rank → ℤ} {x : X.obj.V} (hx : X.p.proj a x = x)
    (b : X.Index) (hb : X.p.basis.repr x b ≠ 0) : X.p.degree b = a := by
  have e := X.p.proj_repr a x b
  by_contra hn
  rw [hx, ite_eq_right hn] at e
  exact hb e

theorem cartanSwap_of_proj {a b : Fin t.rank → ℤ} {x : X.obj.V} {y : Y.obj.V}
    (hx : X.p.proj a x = x) (hy : Y.p.proj b y = y) :
    t.cartanSwap k X Y (x ⊗ₜ[ℂ] y) = t.cartanPhase k a b • (y ⊗ₜ[ℂ] x) := by
  rw [cartanSwap, LinearEquiv.trans_apply, t.cartanFactor_homogeneous k
    (X := X) (Y := Y) (support_of_proj hx) (support_of_proj hy), map_smul,
    TensorProduct.comm_tmul]

/-- On a highest vector with any homogeneous second input the unipotent
part acts trivially. -/
theorem longestSwap_highest (a : Weight t k) {b : Fin t.rank → ℤ} {x : X.obj.V} {y : Y.obj.V}
    (hx : GradedHighest a.val X x) (hy : Y.p.proj b y = y) :
    longestSwap hX hY (x ⊗ₜ[ℂ] y) = t.cartanPhase k a.degree b • (y ⊗ₜ[ℂ] x) := by
  rw [longestSwap, LinearEquiv.trans_apply, a.longestFactors_highest hx hX hY,
    cartanSwap_of_proj hx.proj hy]
  rfl

theorem longestSwap_dp {j i : Fin t.rank} (h : Opposes (D) t.longestWord j i)
    (s : Half) (n : ℕ) (z : V) :
    longestSwap hX hY ((X.tensor Y).obj.ρ (dp (D) s i n) z) =
      (Y.tensor X).obj.ρ (dp (D) s i n) (longestSwap hX hY z) := by
  rw [longestSwap, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    h.factors_dp hX hY s n (t.simpleRootFactor_dp k j X Y s n), cartanSwap_twisted]
  rfl

end CatLib.WZW.DynkinType
