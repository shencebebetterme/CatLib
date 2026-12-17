/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:39:13 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.HopfAlgebra.QuasiRep.PrimeBlocks
public import CatLib.HopfAlgebra.FiniteModuleRep.PointedDimension

/-! # Semisimple quasi-Hopf and Hopf algebras of prime-power dimension

The rank of each representation gives its FP dimension, while the
algebra dimension gives the global FP dimension. Thus the categorical
criterion of EGNO 9.14.16 has both its hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace QuasiBialgebra.IsQuasiHopf
variable {k H : Type} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {Q : QuasiBialgebra k H}
    (s : QuasiAntipode Q) (bij : Function.Bijective s.S)

/-- The quasi-Hopf case, for a chosen bijective quasi-antipode. -/
theorem groupTheoretical_of_primePower {p n : ℕ} (hp : p.Prime) (dim : finrank k H = p ^ n) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := s.rigidCategory bij
    letI := Q.monoidalLinear
    letI := fusion s bij
    IsGroupTheoreticalFusion k (FiniteModuleRep k H) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := s.rigidCategory bij
  let := Q.monoidalLinear
  let := fusion s bij
  apply groupTheoretical_of_integral_primePower_over k (n := n) hp
  · intro V
    exact ⟨finrank k V.V, by simpa only [Int.cast_natCast] using fusion_rank s bij V⟩
  · exact (fusion_dimension s bij).trans (congrArg Nat.cast dim)

end QuasiBialgebra.IsQuasiHopf

namespace FiniteModuleRep
variable (k H : Type) [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
local instance : RigidCategory (FiniteModuleRep k H) := rigidCategory (finite_antipode_bijective k H)
attribute [local instance] semisimpleFusion

/-- The Hopf case in the ordinary representation category. -/
theorem groupTheoretical_of_primePower {p n : ℕ} (hp : p.Prime) (dim : finrank k H = p ^ n) :
    IsGroupTheoreticalFusion k (FiniteModuleRep k H) := by
  apply groupTheoretical_of_integral_primePower_over k (n := n) hp
  · intro V
    exact ⟨finrank k V.V, by simpa only [Int.cast_natCast] using fusionFPDim_eq_finrank k H V⟩
  · exact (fusionGlobalFPDim_eq_finrank k H).trans (congrArg Nat.cast dim)

end FiniteModuleRep
end CatLib
