/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:21:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Naturality
public import CatLib.HopfAlgebra.Exponent.Twist
public import CatLib.TensorCategory.Tannaka.TriangularClassification
public import Mathlib.GroupTheory.Exponent
public import CatLib.HopfAlgebra.Quantum.ExtendScalars
public import CatLib.HopfAlgebra.IntegralPairingBaseChange

/-! # The exponent of a group algebra and triangular Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

open scoped MonoidAlgebra
universe u
variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

theorem group_algebra : exponent k k[G] = Monoid.exponent G := by
  have e (n : ℕ) : exponent k k[G] ∣ n ↔ Monoid.exponent G ∣ n := by
    rw [dvd_iff, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    have h (g : G) : (power k k[G] n).ofConv (MonoidAlgebra.of k G g) =
        MonoidAlgebra.of k G (g ^ n) := by
      rw [groupLike_power k k[G] (MonoidAlgebra.isGroupLikeElem_of g), map_pow]
    have one (g : G) : (1 : WithConv (k[G] →ₗ[k] k[G])).ofConv (MonoidAlgebra.of k G g) = 1 := by
      rw [LinearMap.convOne_apply, (MonoidAlgebra.isGroupLikeElem_of (R := k) g).counit_eq_one,
        map_one]
    constructor
    · intro hn g
      apply MonoidAlgebra.of_injective (R := k)
      rw [← h, hn, one, map_one]
    · intro hn
      apply WithConv.ext
      apply (MonoidAlgebra.basis G k).ext
      intro g
      change (power k k[G] n).ofConv (MonoidAlgebra.of k G g) =
        (1 : WithConv (k[G] →ₗ[k] k[G])).ofConv (MonoidAlgebra.of k G g)
      rw [h, hn, map_one, one]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

variable {k} {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H] [CharZero k] (q : QuasitriangularStructure k H)

theorem triangular_split [IsAlgClosed k] (tri : q.IsTriangular) :
    exponent k H ∣ Module.finrank k H := by
  obtain ⟨P, _, _, z, hz, sq, J, ⟨e,_⟩⟩ := q.exists_groupAlgebra_twist tri
  let := TwistedBy.hopfAlgebra J.property
  let : FiniteDimensional k (TwistedBy J.val) := inferInstanceAs (FiniteDimensional k k[P])
  have d : Module.finrank k H = Nat.card P :=
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis P k))
  rw [d, congr k e, twist J.property, group_algebra]
  exact Group.exponent_dvd_nat_card

/-- Theorem 4.2 over an arbitrary field of characteristic zero. -/
theorem triangular (tri : q.IsTriangular) : exponent k H ∣ Module.finrank k H := by
  let K := AlgebraicClosure k
  have : IsSemisimpleRing (K ⊗[k] H) := IntegralPairing.isSemisimpleRing_baseChange k K H
  have h := triangular_split (q.baseChange K) (QuasitriangularStructure.IsTriangular.baseChange K q tri)
  rwa [baseChange, Module.finrank_baseChange] at h

end CatLib.HopfExponent
