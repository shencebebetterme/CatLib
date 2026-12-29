/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:47:46 +08:00
-/
module

public import CatLib.Models.Ising.TensorClassification
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing
public import CatLib.TensorCategory.Pivotal.PairingNorm
import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
import CatLib.Models.TambaraYamagami.GoodReduction
import CatLib.FusionCategory.GoodReduction.VacuumNorm

/-! # Detecting the tensor sign on the spin line

Closing a self-pairing on the noninvertible simple gives the reciprocal
of the Tambara–Yamagami scalar. The argument needs neither a braiding nor
a pivotal structure, so it detects the underlying tensor class.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Self-pairing traces on isomorphic simples agree, independently of
the exact pairings. -/
theorem SelfPairing.trace_eq_of_iso (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] {X Y : C} [Simple Y]
    (p : ExactPairing X X) (q : ExactPairing Y Y) (e : X ≅ Y) :
    pairingTrace k p p = pairingTrace k q q := by
  obtain ⟨s,hs⟩ := SelfPairing.transport e p
  have h := SelfPairing.loop_eq (k := k) s q fun f => by
    obtain ⟨c,hc⟩ := exists_smul_id_eq (split_of_isAlgClosed C k Y) f
    exact ⟨c,hc.symm⟩
  exact (pairingTrace_eq_iff _ _ _ _).mpr (hs.symm.trans (h.trans (pairingTrace_asHom _ _ _)))

namespace Ising
open TambaraYamagami
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The noninvertible simple always carries label one in the rank-three table. -/
theorem Marking.spin_iso (Q : Marking C) {X : C} [Simple X] (h : ¬ IsTensorInvertible X) :
    Nonempty (X ≅ (Q.indices 1).rep) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨e,hu,he⟩ := RankThree.model_numbering Q
  rw [numbering_unique he Q.table] at hu
  obtain ⟨i,hi⟩ := Q.indices.surjective (SimpleClass.of X)
  let u := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso X
  have n : i ∉ RankThree.invertibleLabels .ising := fun a =>
    h (((RankThree.model_tensorInvertible_iff .ising Q.indices hu Q.table i).mpr a).of_iso u)
  have eq : i = 1 := (by decide : ∀ j, j ∉ RankThree.invertibleLabels .ising → j = 1) i n
  subst i
  exact ⟨u.symm⟩

private theorem duality_trace (χ : ZMod 2 → ZMod 2 → ℂˣ) (τ : ℂ) [IsParameterPair χ τ] :
    pairingTrace ℂ (linePairing χ τ .duality) (linePairing χ τ .duality) = τ⁻¹ := by
  let P := rigidForm χ τ
  have h := P.pairing_trace .duality .duality rfl rfl
  have e : P.vacuumEntry .duality = τ := (vacuum_forward χ τ .duality).trans (ite_eq_left rfl)
  rw [e] at h
  exact h

/-- In the standard model the spin line has loop value `τ⁻¹`. -/
theorem tensorMarking_spin_trace (ε : ℤˣ) (p : ExactPairing
    ((tensorMarking ε).indices 1).rep ((tensorMarking ε).indices 1).rep) :
    pairingTrace ℂ p p = (cyclicTau 2 ε)⁻¹ := by
  let χ := cyclicBicharacter 2
  let τ := cyclicTau 2 ε
  let e : ((tensorMarking ε).indices 1).rep ≅ line χ τ .duality :=
    SimpleClass.repOfIso (line χ τ .duality)
  exact (SelfPairing.trace_eq_of_iso ℂ p (linePairing χ τ .duality) e).trans (duality_trace χ τ)

/-- Intrinsic detection of the normalization in any Ising categorification. -/
theorem Marking.spin_trace (Q : Marking C) {X : C} [Simple X] (h : ¬ IsTensorInvertible X)
    (p : ExactPairing X X) : pairingTrace ℂ p p = (cyclicTau 2 Q.sign)⁻¹ := by
  obtain ⟨E,mon,add,lin⟩ := (isTensorEquivalent_iff _ _ _).mp Q.tensor
  let e := E.functor.mapIso (Q.spin_iso h).some ≪≫ (Q.map (tensorMarking Q.sign) E 1).some
  let := p
  let t := mapExactPairing E.functor X X
  obtain ⟨q,_⟩ := SelfPairing.transport e t
  exact (pairingTrace_map ℂ E.functor (X := X) (Y := X)).symm.trans
    ((SelfPairing.trace_eq_of_iso ℂ t q e).trans (tensorMarking_spin_trace Q.sign q))

end Ising
end CatLib
