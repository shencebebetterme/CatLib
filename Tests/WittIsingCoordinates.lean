/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:30:23 +08:00
-/
import CatLib.FusionCategory.Witt.IsingCoordinates

/-! # The eight odd-indexed Ising Witt classes -/

noncomputable section
open CatLib CatLib.Witt CatLib.Ising
set_option backward.isDefEq.respectTransparency false

example (n : ℤ) (h : Odd n) :
    classOf (indexed n h).model = n • classOf Ising.model :=
  indexed_class n h

example (i : Fin 8) : (chargeAt i).wittIndex = 2 * (i.val : ZMod 16) + 1 := by
  simp [chargeAt]

example {X Y : Model ℂ} (Q : Marking X.C) (R : Marking Y.C) :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence ℂ X.C Y.C) :=
  Q.witt_iff_braided R

example (L : List Charge) (h : Odd L.length) :
    ∃! z : Charge, classOf z.model = classOf (Model.tensorList (L.map Charge.model)) :=
  (tensorList_ising_iff L).mpr h

example (L : List Charge) (h : Even L.length) :
    classOf (Model.tensorList (L.map Charge.model)) ∈ pointedSubgroup ℂ :=
  (tensorList_pointed_iff L).mpr h

example : classOf (Model.tensorList [(chargeAt 0).model,(chargeAt 3).model]) =
    classOf (Model.tensorList [(chargeAt 1).model,(chargeAt 2).model]) := by
  apply (tensorList_class_eq_iff [chargeAt 0,chargeAt 3] [chargeAt 1,chargeAt 2]).mpr
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,chargeAt,
    Charge.wittIndex_indexed]
  decide

example : classOf ((indexed 3 ⟨1,rfl⟩).model.tensor (indexed (-3) ⟨-2,rfl⟩).model) =
    0 := by
  rw [tensor_class,indexed_class,indexed_class,neg_smul,add_neg_cancel]

#print axioms CatLib.Ising.Charge.oddEquiv
#print axioms CatLib.Ising.indexed_class
#print axioms CatLib.Ising.Marking.witt_iff_braided
#print axioms CatLib.Ising.tensorList_class_eq_iff
#print axioms CatLib.Ising.tensorList_pointed_iff
#print axioms CatLib.Ising.tensorList_ising_iff
