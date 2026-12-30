/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:52:03 +08:00
-/
import CatLib.FusionCategory.Center.CanonicalIntervals
import CatLib.FusionCategory.Pointed.AlgebraChains
import CatLib.FusionCategory.Pointed.AlgebraTransport

/-! Regression checks for pointed subalgebras, factorization of
indices, and the canonical algebra of a fusion center. -/

open CategoryTheory MonoidalCategory CatLib CatLib.CondensableAlgebraClass
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

section
variable [BraidedCategory C] {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A)

include a in
example (H : Subgroup (Skeleton C)ˣ) (le : H ≤ a.invertibleSupport) (nz : (Nat.card H : k) ≠ 0) :
    ∃! P : pointedEtaleSubalgebras k A, P.property.1.invertibleSupport = H :=
  (a.existsUnique_pointedSubalgebra_iff H).mpr ⟨le, nz⟩

example (P : pointedEtaleSubalgebras k A) :
    fusionFPDim k (P.val : Mon C).X = Nat.card (a.pointedSubobjectInterval P) :=
  a.fpDim_pointedSubobjectIntervalOfEq rfl P

example (x y : CondensableAlgebraClass k C) (h : x ≤ y.pointedPart) (n : ℕ)
    (d : n ∣ (support x).val.relIndex (support y.pointedPart).val) :
    ∃ z, x ≤ z ∧ z ≤ y.pointedPart ∧ fpIndex x z = n :=
  (exists_intermediate_iff_dvd h (pointedPart_idem y) n).mpr d

example (x y : CondensableAlgebraClass k C) (h : x ≤ y.pointedPart) :
    ∃ q : LTSeries (CondensableAlgebraClass k C), q.head = x ∧ q.last = y.pointedPart ∧
      fpIndices q =
        (((support x).val.relIndex (support y.pointedPart).val).primeFactorsList.reverse.map
          Nat.cast) ∧ ∀ i : Fin q.length, q i.castSucc ⋖ q i.succ :=
  (exists_saturated_series_iff h (pointedPart_idem y) _).mpr (List.reverse_perm _)

end

section
open CatLib.FusionCenter
attribute [local instance] centerRigid
variable [IsFusionCategory k (Center C)]
attribute [local instance] fusionOfCenter centerCondensableAction

example : Nat.card (pointedEtaleSubalgebras k (canonicalAlgebra k C).X) =
    Nat.card (Subgroup (semisimpleUniversalGradingGroup k C →* kˣ)) :=
  Nat.card_congr (canonicalCharacterSubobjects k C).toEquiv

end

#print axioms CatLib.IsConnectedEtaleAlgebraObject.pointedSubobjectInterval
#print axioms CatLib.IsConnectedEtaleAlgebraObject.mapPointedSubalgebras_over
#print axioms CatLib.CondensableAlgebraClass.exists_saturated_series_iff
#print axioms CatLib.FusionCenter.canonicalCharacterSubobjects
