/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:39:20 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.FusionCategory.Grading.PrimeSquare
public import CatLib.HopfAlgebra.Descent.Commutativity
public import CatLib.HopfAlgebra.FiniteModuleRep.PointedDimension
public import CatLib.HopfAlgebra.Functions.GroupAlgebra
public import CatLib.HopfAlgebra.CosemisimpleCharZero
public import CatLib.GroupTheory.PrimeSquare

/-! # Semisimple Hopf algebras of prime-square dimension (EGNO 9.14.10)

The complex representation category is integral and pointed. Commutativity
descends to the ground field and applies to the dual as well. The group
algebra conclusion uses algebraic closedness.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeSquareDimension
open Module CategoryTheory FiniteModuleRep
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- The integral case of the categorical classification applies to all semisimple
complex Hopf algebras in dimension p², including p = 2. -/
theorem commute_complex (H : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H] {p : ℕ} (hp : p.Prime) (dim : finrank ℂ H = p^2) (a b : H) :
    Commute a b := by
  let C := FiniteModuleRep ℂ H
  let := CatLib.FiniteModuleRep.finiteRigid (k := ℂ) (H := H)
  let := semisimpleFusion ℂ H
  let := SimpleClass.fintype ℂ C
  apply commute_of_pointed ℂ H _ a b
  apply FusionGrading.pointed_of_integral_prime_square hp
  · exact (fusionGlobalFPDim_eq_finrank ℂ H).trans (congrArg Nat.cast dim)
  · exact fun X => ⟨(finrank ℂ X.V : ℤ),by simpa using fusionFPDim_eq_finrank ℂ H X⟩

variable (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [IsSemisimpleRing H] {p : ℕ} (hp : p.Prime) (dim : finrank k H = p^2)
include hp dim

theorem commute (a b : H) : Commute a b :=
  ScalarDescent.commute_of_complex k H (fun A _ _ _ _ d => commute_complex A hp (d.trans dim)) a b

theorem dual_commute (a b : WithConv (Module.Dual k H)) : Commute a b := by
  let D := WithConv (Module.Dual k H)
  let := QuantumDouble.dualHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  let : IsArtinianRing D := IsArtinianRing.of_finite k D
  let : IsSemisimpleRing D := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    (IntegralPairing.cosemisimple_of_semisimple_charZero k H).jacobson_eq_bot
  have d := (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq.trans (Subspace.dual_finrank_eq ..)
  exact commute k D hp (d.trans dim) a b

variable [IsAlgClosed k]

theorem card_groupLike : Nat.card (GroupLike k H) = p^2 :=
  (FiniteFunctions.card_groupLike_of_dual_commute k H (dual_commute k H hp dim)).trans dim

/-- The group-algebra isomorphism over the algebraically closed ground field. -/
def groupAlgebraEquiv : MonoidAlgebra k (GroupLike k H) ≃ₐc[k] H :=
  FiniteFunctions.groupAlgebraEquiv_of_dual_commute k H (dual_commute k H hp dim)

/-- EGNO 9.14.10 over the algebraically closed ground field. Either
the cyclic group of order p² or the elementary abelian group occurs. -/
theorem classification : Nonempty (MonoidAlgebra k (Multiplicative (ZMod (p^2))) ≃ₐc[k] H) ∨
    Nonempty (MonoidAlgebra k (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃ₐc[k] H) := by
  let e := groupAlgebraEquiv k H hp dim
  rcases group_prime_square_cases hp (card_groupLike k H hp dim) with f | f
  · exact Or.inl ⟨(MonoidAlgebra.domCongrBialgEquiv k k f.some).trans e⟩
  · exact Or.inr ⟨(MonoidAlgebra.domCongrBialgEquiv k k f.some).trans e⟩

omit [IsAlgClosed k] in
/-- The same conclusion after extension from an arbitrary characteristic-zero
field. It need not descend to the original field. -/
theorem classification_baseChange (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K] :
    Nonempty (MonoidAlgebra K (Multiplicative (ZMod (p^2))) ≃ₐc[K] (K ⊗[k] H)) ∨
      Nonempty (MonoidAlgebra K (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃ₐc[K] (K ⊗[k] H)) := by
  let := Algebra.charZero_of_charZero k K
  let := IntegralPairing.isSemisimpleRing_baseChange k K H
  exact classification K (K ⊗[k] H) hp ((Module.finrank_baseChange ..).trans dim)

end CatLib.PrimeSquareDimension
