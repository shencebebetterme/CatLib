/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:44:03 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.PointedAntipode
public import CatLib.HopfAlgebra.QuasiExponent.Convolution
public import CatLib.HopfAlgebra.QuasiExponent.Monodromy
public import CatLib.HopfAlgebra.PointedConvolution

/-! # The quasi-exponent of a pointed Hopf algebra and its twists -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

set_option maxHeartbeats 800000
variable [CharZero k]

local notation "G" => GroupLike k H
local notation "E" => Monoid.exponent (G)

theorem group_dvd : (E) ∣ qexp k H :=
  Monoid.exponent_dvd.mpr (groupLike_order k H)

/-- Theorem 4.6. A twisted power over a full period of the antipode
square is unipotent for convolution if it fixes every grouplike at one. -/
theorem pointed (pt : IsPointedCoalgebra k H) : qexp k H = (E) := by
  refine Nat.dvd_antisymm ((convolution_test k H _).mpr
    ⟨pointed_square k H pt, pt.nilpotent ?_⟩) (group_dvd k H)
  intro g
  rw [ofConv_sub,LinearMap.sub_apply,groupLike_power k H g.isGroupLikeElem_val,
    ← GroupLike.val_pow, Monoid.pow_exponent_eq_one,GroupLike.val_one,
    LinearMap.convOne_apply,g.isGroupLikeElem_val.counit_eq_one,map_one,sub_self]

variable {k H} {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

/-- Corollary 3.5 for the entire group. -/
theorem twist_group_dvd :
    letI := TwistedBy.hopfAlgebra hJ
    Monoid.exponent (GroupLike k (TwistedBy J)) ∣ qexp k H := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  rw [← QuasiExponent.twist hJ]
  exact group_dvd k _

/-- Corollary 4.7. The twist itself need not be pointed. -/
theorem pointed_twist_dvd (pt : IsPointedCoalgebra k H) :
    letI := TwistedBy.hopfAlgebra hJ
    Monoid.exponent (GroupLike k (TwistedBy J)) ∣ (E) := by
  rw [← pointed k H pt]
  exact twist_group_dvd hJ

/-- Corollary 4.8. -/
theorem pointed_twist (pt : IsPointedCoalgebra k H) :
    letI := TwistedBy.hopfAlgebra hJ
    IsPointedCoalgebra k (TwistedBy J) →
      Monoid.exponent (GroupLike k (TwistedBy J)) = (E) := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  intro h
  rw [← pointed k H pt,← pointed k _ h,QuasiExponent.twist hJ]

end CatLib.QuasiExponent
