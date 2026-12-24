/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:17:48 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Cosemisimple
public import CatLib.HopfAlgebra.Exponent.AntipodeSquare

/-! # Antipode orders of semisimple braided Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.Bosonization
open Coalgebra OrderedPresentation
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H V : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [Algebra k V] [Coalgebra k V] (b : BraidedHopfAlgebra k H V)

open HopfExponent.Coaction IntegralPairing Module

theorem coordinates : Coordinates b.coaction b.action b.antipode
    (inclusion b) (j b).toLinearMap (p b) :=
  ⟨p_j b,p_left b,p_right b,antipode_j b⟩

variable [FiniteDimensional k H] [FiniteDimensional k V]
    [IsSemisimpleRing H] [IsSemisimpleRing V]

theorem braided_cubic (cv : IsCosemisimpleCoalgebra k V) (ch : IsCosemisimpleCoalgebra k H) :
    orderOf b.antipode ∣ 2 * finrank k H ^ 3 := by
  let := semisimple b
  exact cubic_bound (coordinates b) (antipode_sq_and_finrank (cosemisimple b cv ch)).1
    b.antipode_colinear ch

variable [CharZero k]

theorem braided_order : orderOf b.antipode ∣ 2 * HopfExponent.exponent k H := by
  let := semisimple b
  exact HopfExponent.Coaction.order b.coaction b.action b.antipode b.antipode_colinear
    (square (coordinates b) (antipode_sq_eq_one k (Smash b)) b.antipode_colinear)
    (antipode_sq_eq_one k H)

theorem braided_cubic_charZero : orderOf b.antipode ∣ 2 * finrank k H ^ 3 :=
  (braided_order b).trans (Nat.mul_dvd_mul_left _
    (HopfExponent.cubic k H (cosemisimple_of_semisimple_charZero k H)))

theorem braided_triangular (q : QuasitriangularStructure k H) (tri : q.IsTriangular) :
    orderOf b.antipode ∣ 2 * finrank k H :=
  (braided_order b).trans (Nat.mul_dvd_mul_left _ (HopfExponent.triangular q tri))

end CatLib.YetterDrinfeld.Bosonization
