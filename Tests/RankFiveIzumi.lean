/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:09:24 +08:00
-/
module

import CatLib.Classification.RankFive.Izumi.Classes

/-! # Reduction and unmarked tensor classes of the rank-five Izumi–Xu row -/

open CategoryTheory MonoidalCategory CatLib CatLib.RankFive CatLib.CyclicTwo CatLib.CategoricalGroupAction
open CatLib.FusionTable CatLib.TensorCategory

example (P : Realization.{1,0} ℂ (table_laws .izumiEquivariantization)) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D)
      (f : Fin 4 ≃ SimpleClass D),
      categoryTable ℂ f = RankFour.Model.nearGroupC3Six.table ∧
      (∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) ∧
      IsTensorEquivalent ℂ P.C (EquivariantObject Two D) :=
  Izumi.tensor_reduction P.table_eq

open scoped CatLib.IzumiXu.Reflection

example : ∃ z : SimpleClass (Center IzumiXu.Reflection.Fixed),
    Nonempty (z.rep.1 ≅ (IzumiXu.Reflection.numbering 1).rep) ∧
    Nonempty (z.rep ⊗ z.rep ≅ 𝟙_ (Center IzumiXu.Reflection.Fixed)) ∧
    (β_ z.rep z.rep).hom = 𝟙 _ :=
  Izumi.central_involution IzumiXu.Reflection.catalog

open CatLib.IzumiXu CatLib.IzumiXu.Action CatLib.IzumiXu.Galois

example (σ : ℂ ≃+* ℂ) (U : Harmonic.Mat) (h : Harmonic.Symmetry U) :
    ∃ (u : Gauge) (E : Space .six σ ≌ Space .six σ)
      (_ : E.functor.Monoidal) (_ : E.functor.Linear ℂ),
      SingleBlock u (block (U.map σ)) ∧
      (coefficients .six σ).Carries E.functor id (vertex u) := by
  obtain ⟨u,p,q⟩ := transport_from_symmetry σ h
  obtain ⟨E,m,l,c⟩ := (coefficients .six σ).carries_of_fixed u p
  exact ⟨u,E,m,l,q,c⟩

universe u v

example {C : Type u} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFive.table .izumiEquivariantization) :
    ∃! b : Bool × Bool,
      IsTensorEquivalent ℂ (IzumiXu.Reflection.realization.conjugate (automorphism .six b)).C C :=
  RankFive.Izumi.exists_unique h

example : Nat.card (Quotient
    (Realization.tensorSetoid.{u,v,0} ℂ (RankFive.table_laws .izumiEquivariantization))) = 4 :=
  RankFive.Izumi.tensor_card

example (D : Type u) [CategoryTheory.Category.{v} D] [FusionCategory ℂ D]
    [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D] :
    (∃ e : Fin 5 ≃ SimpleClass (EquivariantObject Two D),
       categoryTable ℂ e = RankFive.table .izumiEquivariantization) ↔
      ∃ f : Fin 4 ≃ SimpleClass D, categoryTable ℂ f = RankFour.Model.nearGroupC3Six.table ∧
        ∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D CyclicTwo.flip) i =
          fusionDualClass ℂ i :=
  RankFive.Izumi.equivariantization_table_iff D

example (b : Bool × Bool) :
    RankFive.Izumi.reductionEquiv.{u,v}
      (Quotient.mk RankFive.Izumi.tensorRel (RankFive.Izumi.representative b)) =
      IzumiXu.Galois.four .six b := by
  simp

example (σ τ : ℂ ≃+* ℂ) :
    IsTensorEquivalent ℂ (Reflection.realization.conjugate σ).C
        (Reflection.realization.conjugate τ).C ↔
      σ omega = τ omega ∧ σ (d .six) = τ (d .six) := by
  rw [RankFive.Izumi.conjugate_iff,Prod.ext_iff]
  rfl
