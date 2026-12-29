/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:37:22 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Dimension
public import CatLib.Classification.RankFour.AdjointE8.Centrality
public import CatLib.Classification.RankFour.AdjointE8.CentralLift
public import CatLib.NumberTheory.PrimitiveRootPairs
public import CatLib.Classification.Categorifications

/-! # Opposite central scalars on the tensor forms of adjoint E₈

The order-five scalar is an invariant of the tensor category itself. It
distinguishes conjugate forms even when their global dimensions agree.
In particular there are at least eight tensor classes. The argument only
counts the classes that are exhibited and does not assume a reconstruction
of an arbitrary realization by the E₈ algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v

local notation "L" => Model.adjointE8.table_laws

/-- A tensor equivalence must preserve the monodromy of the central lift:
it cannot permute the labels or alter the central structure. -/
theorem phase_eq_of_equivalence (P Q : Realization ℂ L) {z w : ℂ}
    (p : HasCentralMonodromy (P.labels 1).rep z)
    (q : HasCentralMonodromy (Q.labels 1).rep w)
    (h : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) : z = w := by
  obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ P.C Q.C).mp h
  obtain ⟨e⟩ := Model.adjointE8.table_laws.map_simple P.identification Q.identification E
    trivial_automorphisms 1
  exact monodromy_unique P.table_eq p (q.of_map E.functor e)

/-- Complex conjugation never fixes a realization with a primitive
fifth-root central scalar. -/
theorem not_equivalent_conjugate (P : Realization ℂ L) {z : ℂ}
    (p : HasCentralMonodromy (P.labels 1).rep z) (hz : IsPrimitiveRoot z 5) :
    ¬ TensorCategory.IsTensorEquivalent ℂ P.C (P.conjugate starRingAut).C := by
  intro e
  apply Complex.primitive_ne_inv (by decide) hz
  rw [Complex.inv_eq_conj (hz.norm'_eq_one (by decide))]
  exact phase_eq_of_equivalence P (P.conjugate starRingAut) p (p.conjugate starRingAut) e

theorem not_equivalent_conjugate_model :
    ¬ TensorCategory.IsTensorEquivalent ℂ Category (realization.conjugate starRingAut).C :=
  not_equivalent_conjugate realization central_phase primitive_phase

theorem pseudoUnitary_star (P : Realization ℂ L) (h : IsPseudoUnitary P.C) :
    IsPseudoUnitary (P.conjugate starRingAut).C := by
  have a := (pseudoUnitary_iff (C := P.C) ⟨P.identification⟩).mp h
  apply (pseudoUnitary_iff (C := (P.conjugate starRingAut).C)
    ⟨(P.conjugate starRingAut).identification⟩).mpr
  exact (conjugate_globalDim (C := P.C) (starRingAut (R := ℂ))).trans
    ((congrArg (starRingAut (R := ℂ)) a).trans (Complex.conj_ofReal _))

theorem not_equivalent_scalar_star (P : Realization ℂ L) {z : ℂ}
    (p : HasCentralMonodromy (P.labels 1).rep z) (hz : IsPrimitiveRoot z 5)
    (σ : ℂ ≃+* ℂ) :
    ¬ TensorCategory.IsTensorEquivalent ℂ (P.conjugate σ).C
      ((P.conjugate σ).conjugate starRingAut).C :=
  not_equivalent_conjugate (P.conjugate σ) (p.conjugate σ) (hz.map_of_injective σ.injective)

/-- Two inequivalent pseudo-unitary forms are obtained by choosing
opposite central scalars. -/
theorem distinct_pseudoUnitary_forms :
    ∃ P Q : Realization.{1,0} ℂ L, IsPseudoUnitary P.C ∧ IsPseudoUnitary Q.C ∧
      ¬ TensorCategory.IsTensorEquivalent ℂ P.C Q.C := by
  obtain ⟨σ,hσ⟩ := exists_pseudoUnitary_conjugate realization
  let P := realization.conjugate σ.toRingEquiv
  exact ⟨P,P.conjugate starRingAut,hσ,pseudoUnitary_star P hσ,
    not_equivalent_scalar_star realization central_phase primitive_phase σ.toRingEquiv⟩

theorem two_le_pseudoUnitary_count : 2 ≤ Nat.card (Realization.DimensionFiber.{1,0} L perron) := by
  let : Finite (Quotient (Realization.tensorSetoid.{1,0} ℂ L)) :=
    Entry.finite_tensor.{1,0} (.ofLaws L)
  obtain ⟨P,Q,hp,hq,ne⟩ := distinct_pseudoUnitary_forms
  let x : Realization.DimensionFiber L perron :=
    ⟨Quotient.mk _ P,(pseudoUnitary_iff (C := P.C) ⟨P.identification⟩).mp hp⟩
  let y : Realization.DimensionFiber L perron :=
    ⟨Quotient.mk _ Q,(pseudoUnitary_iff (C := Q.C) ⟨Q.identification⟩).mp hq⟩
  let : Nontrivial (Realization.DimensionFiber.{1,0} L perron) :=
    ⟨x,y,fun t => ne ((Realization.tensorSetoid_iff P Q).mp
      (Quotient.exact (congrArg Subtype.val t)))⟩
  exact Finite.one_lt_card

theorem eight_le_tensor_count :
    8 ≤ Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ L)) := by
  rw [tensor_count]
  exact Nat.mul_le_mul_left 4 two_le_pseudoUnitary_count

end CatLib.RankFour.AdjointE8
