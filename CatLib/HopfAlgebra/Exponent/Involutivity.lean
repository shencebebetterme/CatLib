/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:19:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Braided
public import CatLib.HopfAlgebra.YetterDrinfeld.TrivialHopf

/-! # The exact strength of the cubic bound in Corollary 4.4 -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open YetterDrinfeld YetterDrinfeld.Bosonization IntegralPairing Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k : Type u) [Field k]

/-- The printed cubic assertion with no cosemisimplicity premise on V. -/
def BraidedCubic : Prop :=
  ∀ (H V : Type u) [Ring H] [HopfAlgebra k H] [Ring V] [Algebra k V] [Coalgebra k V]
    [FiniteDimensional k H] [FiniteDimensional k V] [IsSemisimpleRing H] [IsSemisimpleRing V],
    IsCosemisimpleCoalgebra k H → ∀ b : BraidedHopfAlgebra k H V,
      orderOf b.antipode ∣ 2 * finrank k H ^ 3

/-- Involutivity of all finite-dimensional semisimple Hopf algebras over k. -/
def SemisimpleInvolutive : Prop :=
  ∀ (V : Type u) [Ring V] [HopfAlgebra k V] [FiniteDimensional k V] [IsSemisimpleRing V],
    HopfAlgebra.antipode k (A := V) ^ 2 = 1

theorem cosemisimple_base : IsCosemisimpleCoalgebra k k := by
  have e : HopfAlgebra.antipode k (A := k) = 1 := by
    apply LinearMap.ext
    intro x
    change HopfAlgebra.antipode k x = x
    calc
      _ = HopfAlgebra.antipode k (x • (1 : k)) := by rw [smul_eq_mul,mul_one]
      _ = x := by rw [map_smul,HopfAlgebra.antipode_one,smul_eq_mul,mul_one]
  exact ((larson_radford k k).mpr (by
    rw [e,one_pow,LinearMap.trace_one,finrank_self,Nat.cast_one]
    exact one_ne_zero)).2

/-- Specializing to H = k and bosonizing give opposite implications. -/
theorem braidedCubic_iff : BraidedCubic k ↔ SemisimpleInvolutive k := by
  constructor
  · intro h V _ _ _ _
    have e := h k V (cosemisimple_base k) (TrivialHopf.braided k k V)
    rw [finrank_self,one_pow,mul_one,orderOf_dvd_iff_pow_eq_one] at e
    exact e
  · intro h H V _ _ _ _ _ _ _ _ _ ch b
    let := semisimple b
    exact Coaction.cubic_bound (coordinates b) (h (Smash b)) b.antipode_colinear ch

theorem braidedCubic_charZero [CharZero k] : BraidedCubic k :=
  (braidedCubic_iff k).mpr fun V _ _ _ _ => antipode_sq_eq_one k V

end CatLib.HopfExponent
