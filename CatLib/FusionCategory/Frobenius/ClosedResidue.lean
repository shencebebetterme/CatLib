/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:58:27 +08:00
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Algebraic closedness after taking the residue field

A monic polynomial over the residue field has a monic lift of the same
degree. Any root of this lift belongs to the valuation ring by integral
closedness, hence reduces to a root of the original polynomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Polynomial IsLocalRing
set_option backward.isDefEq.respectTransparency false

theorem closed_residue {L : Type*} [Field L] [IsAlgClosed L] (V : ValuationSubring L) :
    IsAlgClosed (ResidueField V) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have h : p ∈ lifts (residue V) :=
    (mem_lifts _).mpr (Polynomial.map_surjective _ residue_surjective p)
  obtain ⟨q, hq, hd, hm⟩ := lifts_and_degree_eq_and_monic h hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L q
    (by rw [hd]; exact (degree_pos_of_irreducible hi).ne')
  have hxi : IsIntegral V x := ⟨q, hm, hx⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hxi
  have ha : q.eval a = 0 := by
    apply (show Function.Injective V.subtype from Subtype.val_injective)
    rw [map_zero, ← eval_map_apply]
    rw [← eval_map_algebraMap] at hx
    exact hx
  exact ⟨residue V a, by rw [← hq, eval_map_apply, ha, map_zero]⟩

end CatLib.Frobenius.ValuedDescent
