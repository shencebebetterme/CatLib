/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:33:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalizeFractions
public import CatLib.FusionCategory.Frobenius.WittPermutations

/-! # Specializing the action on the algebraic open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

namespace Layer

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K] (A : Layer m a y L f) (B : LiftData k m a y c Y)
variable [IsAlgClosed k]

abbrev total := (A.lift_frames B).atlas.openRing

abbrev localChart (i) := (A.lift_frames B).atlas.localRing i

/-- The output of lifting sections on this finite layer. -/
structure Algebraized : Prop where
  cover : OpenLift m (lift p (action (fieldOf k a)))
    (openBase (embed p k K) (weight c)) (A.total B)
  onto : ∀ i, (A.localChart B i).map constantCoeff = charts (weight a) L i
  fixed : ∀ i, A.localChart B i ⊓ invariants (lift p (action (fieldOf k a))) =
    baseRing (embed p k K) (weight c) i
  int : ∀ i, ∀ x ∈ A.localChart B i, IsIntegral (baseRing (embed p k K) (weight c) i) x

namespace Algebraized

variable {A B} (H : A.Algebraized B)

theorem kernel (g : Gal(K/(fieldOf k a))) :
    H.cover.stable.action g = 1 ↔ ∀ z ∈ L, g z = z := by
  let i := anyChoice E
  let M := A.symmetries B
  rw [← map_one H.cover.stable.action]
  change M.stable_open.action g = M.stable_open.action 1 ↔ _
  rw [M.compare_open i,M.eq_iff i (H.onto i),map_one]
  exact (A.normal i).separates A.contains _ g

include H in
theorem local_kernel (i) (g : Gal(K/(fieldOf k a))) :
    ((A.symmetries B).local_stable i).action g = 1 ↔ ∀ z ∈ L, g z = z := by
  let M := A.symmetries B
  rw [← map_one (M.local_stable i).action,M.eq_iff i (H.onto i),map_one]
  exact (A.normal i).separates A.contains _ g

end Algebraized
end Layer

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
