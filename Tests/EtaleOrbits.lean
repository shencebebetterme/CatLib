/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:27:55 +08:00
-/
import CatLib.Classification.Modular.ToricData

/-! # Braided, ribbon and marked-data actions on étale algebras -/

open CatLib CategoryTheory CatLib.LowRankPointed
open Toric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

example : Nat.card (BraidedAutEquivClass ℂ Label.toric.Model) = 2 :=
  card_braided LinearBraidedEquivalence.refl

example : Nat.card (RibbonStructure Label.toric.Model) = 4 :=
  card_ribbon_structures LinearBraidedEquivalence.refl

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (E : LinearBraidedEquivalence ℂ Label.toric.Model C)

example : ∃ A B : Mon C, IsLagrangianAlgebra ℂ A.X ∧ IsLagrangianAlgebra ℂ B.X ∧
    ¬ Nonempty (A ≅ B) ∧ Nonempty ((exchange E).equiv.functor.mapMon.obj A ≅ B) ∧
      Nonempty ((exchange E).equiv.functor.mapMon.obj B ≅ A) :=
  exchanged_lagrangians E

example (i : Fin 3) :
    (∃ F : LinearBraidedEquivalence ℂ C C,
      TensorCategory.PreservesTwist F.equiv.functor (ribbon E i).θ (ribbon E i).θ ∧
      F.condensableClasses (electric E) = magnetic E) ↔ i ≠ 1 :=
  (ribbon_exchange_iff E _).trans ((exchange_preserves_iff E _).symm.trans
    (exchange_preserves_ribbon E i))

example : ¬ (electric E).TrivialTwist (ribbon E 2) ∧
    ¬ (magnetic E).TrivialTwist (ribbon E 2) ∧
    TensorCategory.PreservesTwist (exchange E).equiv.functor (ribbon E 2).θ (ribbon E 2).θ := by
  rw [electric_trivial_iff, magnetic_trivial_iff, signs_ribbon, exchange_preserves_ribbon]
  decide +kernel

example : ¬ ∃ e : ModularDataEquiv ℂ (ribbon E 1) (ribbon E 1),
    e.etaleEquiv (Toric.modular E _) (by rw [Toric.rank E]; decide) (electric E) = magnetic E := by
  rw [data_exchange_iff, ← exchange_preserves_iff, exchange_preserves_ribbon]
  exact not_not.mpr rfl

example (i : Fin 3) :
    (Nat.card ((ribbon E i).autoSubgroup ℂ), Nat.card (ModularDataEquiv ℂ (ribbon E i) (ribbon E i)),
      Nat.card (MulAction.orbitRel.Quotient (BraidedAutEquivClass ℂ C)
        (CondensableAlgebraClass ℂ C)),
      Nat.card (MulAction.orbitRel.Quotient ((ribbon E i).autoSubgroup ℂ)
        (CondensableAlgebraClass ℂ C))) =
      ![(2, 2, 2, 2), (1, 1, 2, 3), (2, 2, 2, 2)] i := by
  rw [Toric.counts E, signs_ribbon]
  fin_cases i <;> simp

variable {r : RibbonStructure C} (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
include m lo hi

example (x y : CondensableAlgebraClass ℂ C) (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    y ∈ MulAction.orbit (BraidedAutEquivClass ℂ C) x :=
  (m.braided_condensable_orbit lo hi x y).mpr (iff_of_false hx hy)

example (x y : CondensableAlgebraClass ℂ C) :
    (∃ e : ModularDataEquiv ℂ r r, e.etaleEquiv m hi x = y) ↔
      y ∈ MulAction.orbit (r.autoSubgroup ℂ) x :=
  (m.etaleData_orbit lo hi _ _).trans (m.ribbon_condensable_orbit lo hi _ _).symm

example (h : ¬ Nonempty (LinearBraidedEquivalence ℂ Label.toric.Model C)) :
    (m.etaleRepresentation lo hi).ker = ⊤ := by
  rw [m.etaleRepresentation_kernel lo hi, ite_eq_right h]

#print axioms Toric.exchanged_lagrangians
#print axioms Toric.ribbonOrbitEquiv
#print axioms Toric.counts
#print axioms RibbonStructure.IsModular.condensable_exchange
#print axioms RibbonStructure.IsModular.condensable_ext
#print axioms RibbonStructure.IsModular.etaleRepresentation_kernel
#print axioms RibbonStructure.IsModular.card_etaleData_orbits
