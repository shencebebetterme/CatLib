/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:29:33 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Classes
public import CatLib.Classification.RankThree.EvenE6.NoBraiding

/-! # Rank-three even E₆ categorifications and the braiding obstruction -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.RankThree CatLib.TensorCategory
open CatLib.FusionTable CatLib.EvenE6
set_option backward.isDefEq.respectTransparency false

universe u v

example (P : Realization.{u,v} ℂ (table_laws .evenE6)) :
    ∃! a : Parameter, IsTensorEquivalent ℂ a.Space P.C :=
  EvenE6.exists_unique P.labels P.table_eq

example (P : Realization.{u,v} ℂ (table_laws .evenE6)) :
    ∃ (a : Parameter) (E : a.Space ≌ P.C), E.functor.Linear ℂ ∧
      Nonempty E.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence E (a.numbering i) = P.labels i :=
  EvenE6.recognize P.labels P.table_eq

example : Parameter.original.model.data = EvenE6.recoupling := by
  rw [Parameter.original_model]
  rfl

example (a b : Parameter) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, a.model.map σ.toRingEquiv.toRingHom = b.model := by
  obtain ⟨σ,_,_,h⟩ := a.model_conjugate b
  exact ⟨σ,h⟩

example (x y : Bool × Bool) :
    IsTensorEquivalent ℂ (Parameter.signs x).Space (Parameter.signs y).Space ↔ x = y := by
  rw [Parameter.equivalent_iff,Parameter.signs.injective.eq_iff]

example : Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ (table_laws .evenE6))) = 4 :=
  EvenE6.tensor_card

example (a : Parameter) : IsEmpty (BraidedCategory a.Space) :=
  EvenE6.no_braiding a.numbering a.table_eq

example : IsEmpty (BraidedRealization.{u,v} ℂ (table_laws .evenE6)) :=
  EvenE6.no_braided_realization

example (P : RibbonRealization.{u,v} ℂ (table_laws .evenE6)) : False :=
  EvenE6.no_braided_realization.false P.toBraidedRealization

#print axioms CatLib.Frobenius.BraidCoordinates.exists_gauge_of_lines
#print axioms CatLib.EvenE6.exists_unique
#print axioms CatLib.EvenE6.tensor_card
#print axioms CatLib.EvenE6.no_braiding
