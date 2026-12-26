/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:04:30 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RankTransfer
public import CatLib.FusionCategory.Finiteness.SemisimpleHopf
public import CatLib.HopfAlgebra.FiniteModuleRep.PointedDimension
public import CatLib.HopfAlgebra.QuasiRep.PrimeBlocks
public import CatLib.TensorCategory.Reconstruction.Quasi.HopfClassification

/-! # Rank finiteness for semisimple Hopf and quasi-Hopf algebras

A bound on the number of simple blocks bounds the dimension of the
semisimple algebra. For quasi-Hopf algebras we obtain a single normalized
twist, as in quantum-topology R221 (4934c65). For ordinary Hopf algebras
the finiteness of fiber functors gives finiteness up to Hopf isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {I : Type u} {n : ℕ}

namespace QuasiBialgebra
open FiniteModuleRep

section Single
variable {k} {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsSemisimpleRing A] {Q : QuasiBialgebra k A} (hQ : Q.IsQuasiHopf)

include hQ in
omit [CharZero k] in
theorem IsQuasiHopf.weaklyIntegral :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := hQ.choose.rigidCategory hQ.choose_spec
    letI := Q.monoidalLinear
    letI := IsQuasiHopf.fusion hQ.choose hQ.choose_spec
    IsWeaklyIntegralFusion (C := FiniteModuleRep k A) k := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := hQ.choose.rigidCategory hQ.choose_spec
  let := Q.monoidalLinear
  let := IsQuasiHopf.fusion hQ.choose hQ.choose_spec
  exact ⟨Module.finrank k A, by simpa only [Int.cast_natCast] using
    IsQuasiHopf.fusion_dimension hQ.choose hQ.choose_spec⟩

include hQ in
theorem IsQuasiHopf.finrank_le_of_rank_le
    (hr : Nat.card (SimpleClass (FiniteModuleRep k A)) ≤ n) :
    Module.finrank k A ≤ weaklyIntegralDimensionBound n := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := hQ.choose.rigidCategory hQ.choose_spec
  let := Q.monoidalLinear
  let := IsQuasiHopf.fusion hQ.choose hQ.choose_spec
  have t := weaklyIntegral_globalFPDim_le_of_rank_le_over k hQ.weaklyIntegral hr
  rw [IsQuasiHopf.fusion_dimension hQ.choose hQ.choose_spec] at t
  exact_mod_cast t

end Single

/-- Representatives are chosen in the family, and each comparison
contains a specific algebra isomorphism and a normalized two-tensor. -/
theorem finite_semisimple_family_of_rank_le
    (H : I → Type v) [∀ i, Ring (H i)] [∀ i, Algebra k (H i)]
    [∀ i, FiniteDimensional k (H i)] [∀ i, IsSemisimpleRing (H i)]
    (Q : ∀ i, QuasiBialgebra k (H i)) (hQ : ∀ i, (Q i).IsQuasiHopf)
    (hr : ∀ i, Nat.card (SimpleClass (FiniteModuleRep k (H i))) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, Nonempty ((Q j).GaugeEquiv (Q i)) := by
  let (i : I) := IsQuasiHopf.fusion (hQ i).choose (hQ i).choose_spec
  obtain ⟨T,hT⟩ := finite_weaklyIntegral_tensor_family_over k (fun i => FiniteModuleRep k (H i))
    (fun i => (hQ i).weaklyIntegral) hr
  refine ⟨T,fun i => ?_⟩
  obtain ⟨j,hj,h⟩ := hT i
  exact ⟨j,hj,((Q j).gauge_iff_tensorEquivalent (Q i) (hQ j)).mpr h⟩

/-- **Rank finiteness up to twist.** The bound is uniform in the algebra
and applies to arbitrary positive matrix block sizes. -/
theorem exists_bound_of_blocks (n : ℕ) :
    ∃ N : ℕ, ∀ (H : Fin (N + 1) → Type v) [∀ i, Ring (H i)] [∀ i, Algebra k (H i)]
      (Q : ∀ i, QuasiBialgebra k (H i)), (∀ i, (Q i).IsQuasiHopf) →
      (∀ i, IsSemisimpleRing (H i)) → (∀ i, FiniteDimensional k (H i)) →
      (∀ i, ∃ d : Fin n → ℕ, (∀ j, 0 < d j) ∧
        Nonempty (H i ≃ₐ[k] ∀ j, Matrix (Fin (d j)) (Fin (d j)) k)) →
      ∃ i j, i ≠ j ∧ Nonempty ((Q i).GaugeEquiv (Q j)) := by
  obtain ⟨N,hN⟩ := exists_bound_weaklyIntegral.{max 1 v,0} k n
  refine ⟨N,fun H _ _ Q hQ ss fin blocks => ?_⟩
  let (i : Fin (N + 1)) := IsQuasiHopf.fusion (hQ i).choose (hQ i).choose_spec
  have rank (i) : Nat.card (SimpleClass (FiniteModuleRep k (H i))) ≤ n := by
    obtain ⟨d,hd,⟨e⟩⟩ := blocks i
    exact (card_simpleClass_of_blocks k (H i) ((hQ i).semisimple_iff_rep.mp (ss i)) hd e).le
  obtain ⟨i,j,ne,h⟩ := hN (fun i => FiniteModuleRep k (H i)) rank (fun i => (hQ i).weaklyIntegral)
  exact ⟨i,j,ne,((Q i).gauge_iff_tensorEquivalent (Q j) (hQ i)).mpr h⟩

end QuasiBialgebra

namespace FiniteQuasiHopfAlgebra

/-- The quotient of all semisimple quasi-Hopf algebras of rank at most n. -/
abbrev SemisimpleRankClasses (n : ℕ) :=
  Quotient (Setoid.comap (fun X : {A : FiniteQuasiHopfAlgebra k // IsSemisimpleRing A.A ∧
    Nat.card (SimpleClass (FiniteModuleRep k A.A)) ≤ n} => X.val) inferInstance)

theorem finite_semisimple_rank_classes (n : ℕ) : Finite (SemisimpleRankClasses k n) := by
  let J := {A : FiniteQuasiHopfAlgebra k // IsSemisimpleRing A.A ∧
    Nat.card (SimpleClass (FiniteModuleRep k A.A)) ≤ n}
  let (i : J) : IsSemisimpleRing i.val.A := i.property.1
  apply (finite_quotient_iff_finite_representatives _).mpr
  exact QuasiBialgebra.finite_semisimple_family_of_rank_le k (fun i : J => i.val.A)
    (fun i => i.val.Q) (fun i => i.val.isQuasiHopf) (n := n) (fun i => i.property.2)

end FiniteQuasiHopfAlgebra

namespace FiniteHopfAlgebra
attribute [local instance] FiniteModuleRep.semisimpleFusion

/-- In the Hopf case, finiteness holds already for Hopf isomorphism. -/
theorem finite_semisimple_family_of_rank_le (H : I → FiniteHopfAlgebra k)
    [∀ i, IsSemisimpleRing (H i).A]
    (hr : ∀ i, Nat.card (SimpleClass (FiniteModuleRep k (H i).A)) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, H i ≈ H j := by
  apply finite_semisimple_family_of_rep_categories k H
  apply finite_weaklyIntegral_tensor_family_over k _ _ hr
  intro i
  exact ⟨Module.finrank k (H i).A, by simpa only [Int.cast_natCast] using
    FiniteModuleRep.fusionGlobalFPDim_eq_finrank k (H i).A⟩

abbrev SemisimpleRankClasses (n : ℕ) :=
  Quotient (Setoid.comap (fun X : {A : FiniteHopfAlgebra k // IsSemisimpleRing A.A ∧
    Nat.card (SimpleClass (FiniteModuleRep k A.A)) ≤ n} => X.val) inferInstance)

theorem finite_semisimple_rank_classes (n : ℕ) : Finite (SemisimpleRankClasses k n) := by
  let J := {A : FiniteHopfAlgebra k // IsSemisimpleRing A.A ∧
    Nat.card (SimpleClass (FiniteModuleRep k A.A)) ≤ n}
  let (i : J) : IsSemisimpleRing i.val.A := i.property.1
  obtain ⟨T,hT⟩ := finite_semisimple_family_of_rank_le k (fun i : J => i.val)
    (n := n) (fun i => i.property.2)
  apply (finite_quotient_iff_finite_representatives _).mpr
  refine ⟨T,fun i => ?_⟩
  obtain ⟨j,hj,h⟩ := hT i
  exact ⟨j,hj,Setoid.symm h⟩

end FiniteHopfAlgebra
end CatLib
