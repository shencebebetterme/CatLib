/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:42:09 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonGauge
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonClasses
public import CatLib.HopfAlgebra.Functions.RibbonCube

/-! # A finite-dimensional obstruction to unmarked ribbon classification

On functions on the binary cube, the two coordinate characters give
equivalent ribbon categories. Over a field of characteristic different
from two there is no R-preserving Hopf automorphism carrying one to
the other. Thus even for finite H, EGNO 8.11.2 on isomorphism classes
requires an appropriate compatibility with the fiber functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonCube
open FiniteFunctions TensorLeg
open scoped TensorProduct CatLib.FiniteFunctions
set_option backward.isDefEq.respectTransparency false

-- Give precedence to the coproduct induced by the group law.
local instance functionCoalgebraStruct (k : Type*) [Field k] :
    CoalgebraStruct k (G → k) := (FiniteFunctions.bialgebra (k := k) (M := G)).toCoalgebraStruct
variable (k : Type*) [Field k]

local notation "E" => pullbackAut k swap
local notation "U" => bicharacterUnit (tensorForm k)

/-- The swap takes R to its gauge transformation. -/
theorem swap_gauge :
    TensorProduct.map (E).toAlgEquiv.toLinearMap (E).toAlgEquiv.toLinearMap (q k).R.val =
      (twistR (U) (q k).R).val := by
  apply (flipUnit (U)).isUnit.mul_left_cancel
  rw [← Units.val_mul]
  have he : flipUnit (U) * twistR (U) (q k).R = (q k).R * (U) := by
    simp [twistR, ← mul_assoc]
  rw [he, Units.val_mul]
  apply eval₂_ext
  intro x y
  rw [map_mul, map_mul, eval₂_map (E).toAlgEquiv.toLinearMap swap (fun _ _ => rfl)]
  change eval₂ k x y (Algebra.TensorProduct.comm k _ _ (U).val) *
    eval₂ k (swap x) (swap y) (bicharacterUnit (braidingForm k)).val =
    eval₂ k x y (bicharacterUnit (braidingForm k)).val * _
  simp only [eval₂_flip, eval₂_bicharacterUnit, ← Units.val_mul, gauge_identity]

/-- The tensor comparison given by the cocycle witnesses an unmarked
ribbon equivalence. -/
theorem ribbonEquivalent :
    (q k).RibbonEquivalent (first k).toRibbonStructure (third k).toRibbonStructure :=
  (q k).ribbonEquivalent_of_gauge (E) (U) (bicharacterTwist _) (swap_gauge k) rfl

theorem preserves_form (e : (G → k) ≃ₐc[k] (G → k)) (he : (q k).MapsR (q k) e)
    (x y : G) :
    braidingForm k (pointAut e x) (pointAut e y) = braidingForm k x y := by
  have h := congrArg (eval₂ k x y) (show _ = (q k).R.val from he)
  rw [eval₂_map e.toAlgEquiv.toLinearMap (pointAut e) (pointAut_apply e)] at h
  apply Units.ext
  change eval₂ k _ _ (bicharacterUnit (braidingForm k)).val =
    eval₂ k _ _ (bicharacterUnit (braidingForm k)).val at h
  simpa only [eval₂_bicharacterUnit] using h

/-- Every automorphism preserving R carries the third axis into the radical.
The first coordinate character is trivial there. -/
theorem preserves_radical (e : (G → k) ≃ₐc[k] (G → k)) (he : (q k).MapsR (q k) e) (t : Bit) :
    e (first k).v.val (1, 1, t) = 1 := by
  let x : G := (1, 1, t)
  let y : G := (1, Multiplicative.ofAdd 1, 1)
  have h := preserves_form k e he x ((pointAut e).symm y)
  rw [MulEquiv.apply_symm_apply] at h
  change sign k (B (pointAut e x) y) = sign k (B x ((pointAut e).symm y)) at h
  simp only [B, x, y, toAdd_one, toAdd_ofAdd, mul_one, mul_zero, zero_mul, add_zero,
    sign_zero] at h
  rw [pointAut_apply]
  exact congrArg Units.val h

theorem not_ribbonIsomorphic (hk : (-1 : k) ≠ 1) :
    ¬ (q k).RibbonIsomorphic (first k) (third k) := by
  rintro ⟨e, he, hv⟩
  have h := preserves_radical k e he (Multiplicative.ofAdd 1)
  rw [hv] at h
  change (sign k 1).val = 1 at h
  rw [sign_one] at h
  exact hk h

/-- Finite-dimensional counterexample without a chosen monoidal identification
of the fiber functors. It also works over algebraically closed fields of
characteristic zero. -/
theorem unmarked_counterexample (hk : (-1 : k) ≠ 1) :
    FiniteDimensional k (G → k) ∧
    (q k).RibbonEquivalent (first k).toRibbonStructure (third k).toRibbonStructure ∧
    ¬ (q k).RibbonIsomorphic (first k) (third k) ∧
    ¬ (q k).RibbonFiberEquivalent (first k).toRibbonStructure (third k).toRibbonStructure := by
  rw [(q k).ribbonFiberEquivalent_iff]
  exact ⟨inferInstance, ribbonEquivalent k, not_ribbonIsomorphic k hk,
    not_ribbonIsomorphic k hk⟩

end CatLib.RibbonCube
