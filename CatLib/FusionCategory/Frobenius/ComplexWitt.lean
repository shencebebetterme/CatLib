/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:40:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricLift
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Localization.Cardinality

/-! # Complex coefficients for the geometric generic fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Witt
open Cardinal
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Countable k] [Infinite k]

omit [Fact p.Prime] [Field k] in
theorem card : #(WittVector p k) = 𝔠 := by
  let e : WittVector p k ≃ (ℕ → k) :=
    ⟨WittVector.coeff,WittVector.mk p,fun _ => rfl,fun _ => rfl⟩
  rw [Cardinal.mk_congr e,← Cardinal.power_def,Cardinal.mk_eq_aleph0 k,Cardinal.mk_nat,
    Cardinal.aleph0_power_aleph0]

theorem closure_card [CharP k p] : #(AlgebraicClosure (FractionRing (W p k))) = 𝔠 := by
  have u : #(FractionRing (W p k)) = 𝔠 := by rw [Cardinal.mk_fractionRing,card]
  exact le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing (W p k)) _).trans
    (max_le u.le aleph0_le_continuum)) (u.ge.trans
      (Cardinal.mk_le_of_injective (algebraMap _ _).injective))

theorem complex [CharP k p] : ∃ i : FractionRing (W p k) →+* ℂ,
    let _ := i.toAlgebra
    IsAlgClosure (FractionRing (W p k)) ℂ := by
  let _ : CharZero (W p k) := witt_zero
  let F := FractionRing (W p k)
  obtain ⟨e⟩ : Nonempty (AlgebraicClosure F ≃+* ℂ) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq (closure_card p k).symm)
      (Cardinal.eq.mp ((closure_card p k).trans mk_complex.symm))
  let i := e.toRingHom.comp (algebraMap F (AlgebraicClosure F))
  let _ := i.toAlgebra
  let l : AlgebraicClosure F →ₐ[F] ℂ := { e.toRingHom with commutes' := fun _ => rfl }
  refine ⟨i,inferInstance,⟨fun z => ?_⟩⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  exact (isAlgebraic_algHom_iff l e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic x)

end Witt

end CatLib.Frobenius.External.Companion.Specialization
