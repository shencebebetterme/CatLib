/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:07:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.AntipodeAction
public import CatLib.HopfAlgebra.Radford.AntipodeCoaction
public import CatLib.HopfAlgebra.Radford.BraidedCoproduct
public import CatLib.HopfAlgebra.Radford.ComoduleCoalgebra
public import CatLib.HopfAlgebra.Radford.UnitCounit

/-! # The braided Hopf algebra of Radford coinvariants (EGNO 8.25.3) -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K) (split : ∀ h : K, π (i h) = h)
local notation "B" => rangeAlgebra i π split

/-- Both antipode equations as identities in the convolution algebra of B. -/
theorem antipode_convolution :
    letI : Coalgebra k B := coalgebra i π split
    let S : B →ₗ[k] B := coinvariantAntipode i π split
    toConv LinearMap.id * toConv S = 1 ∧ toConv S * toConv LinearMap.id = 1 := by
  let : Coalgebra k B := coalgebra i π split
  let S : B →ₗ[k] B := coinvariantAntipode i π split
  let post := (rangeAlgebra i π split).val.convPostcomp (C := B)
  have inj : Function.Injective post := AlgHom.convPostcomp_injective Subtype.val_injective
  have hs := coinvariantAntipode_convolution i π split
  constructor
  · apply inj
    rw [map_mul, map_one]
    exact hs.1
  · apply inj
    rw [map_mul, map_one]
    exact hs.2

/-- Radford's coinvariants form a braided Hopf algebra in left-left
Yetter–Drinfeld coordinates, in arbitrary dimensions over any field. -/
def braidedHopfAlgebra :
    letI : Coalgebra k B := coalgebra i π split
    YetterDrinfeld.BraidedHopfAlgebra k K B := by
  letI : Coalgebra k B := coalgebra i π split
  exact {
    action := moduleAction i π split
    coaction := leftCoaction i π split
    compatible := compatible i π split
    action_one := action_one i π split
    action_mul := action_product i π split
    coaction_one := projectedCoaction_one i π split
    coaction_mul := projectedCoaction_mul i π split
    counit_action := counit_action i π split
    counit_colinear := counit_colinear i π split
    comul_action := projectedComul_action i π split
    comul_colinear := projectedComul_colinear i π split
    counit_one := Bialgebra.counit_one (R := k) (A := A)
    counit_mul := fun x y => Bialgebra.counit_mul x.val y.val
    comul_one := projectedComul_one i π split
    comul_mul := projectedComul_mul i π split
    antipode := coinvariantAntipode i π split
    antipode_action := coinvariantAntipode_action i π split
    antipode_colinear := coinvariantAntipode_colinear i π split
    id_mul_antipode := (antipode_convolution i π split).1
    antipode_mul_id := (antipode_convolution i π split).2 }

end CatLib.RadfordBiproduct

