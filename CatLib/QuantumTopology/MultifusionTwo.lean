/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:33:58 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
public import CatLib.QuantumTopology.LinearGray
public import CatLib.TwoCategory.Gray.LoopInterchange
public import CatLib.TwoCategory.Classification.Multifusion

/-! # The classification model of a CatLib multifusion 2-category

The unit loops carry CatLib's original tensor product and braiding. The
two exchanges agree after the canonical transports to that unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u w

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B}

theorem TensorLinear.loop_braiding [LocallyFiniteSemisimple k B] (h : TensorLinear k G)
    (f g : G.unit ⟶ G.unit) :
    (h.grayCat.endUnitBraided 0).braiding f g = G.braided.braiding f g := by
  apply Iso.ext
  exact eq_of_heq (((h.grayCat.tensorActions 0).endUnitBraiding_inv g f).trans
    (G.braiding_heq f g).symm)

theorem TensorLinear.endUnitBraided [LocallyFiniteSemisimple k B] (h : TensorLinear k G) :
    h.grayCat.endUnitBraided 0 = G.braided := by
  have e := funext fun f => funext fun g => h.loop_braiding f g
  have ext (a b : BraidedCategory (EndMonoidal G.unit))
      (h : a.braiding = b.braiding) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact ext _ _ e

namespace IsMultifusion

/-- The single-object presentation used by the classification theorem. -/
abbrev grayCat (h : IsMultifusion k G) : CatLib.TwoCategory.LinearGrayCat.{w,u} k (Fin 1) :=
  letI := h.finite
  h.linear.grayCat

theorem multifusion (h : IsMultifusion k G) : h.grayCat.IsMultifusion := by
  let := h.finite
  exact ⟨FiniteSemisimple.isFiniteSemisimpleTwoCategory (B := B) k, h.linear.hasDuals h.rigid⟩

/-- Identification of the full braided category of loops at the unit. -/
theorem endUnitBraided (h : IsMultifusion k G) : h.grayCat.endUnitBraided 0 = G.braided := by
  let := h.finite
  exact h.linear.endUnitBraided

end IsMultifusion
end CatLib.TwoCategory.Gray
