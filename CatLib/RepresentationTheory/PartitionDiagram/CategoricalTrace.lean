/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:28 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Dimension
public import CatLib.RepresentationTheory.PartitionDiagram.RowClosure
public import CatLib.CategoryTheory.Linear.CompletedBraided
public import CatLib.TensorCategory.Ribbon.BraidedTrace

/-! # Categorical trace in Deligne's interpolation category

At every parameter in characteristic zero, diagram closure is exactly the
trace for the identity twist. No semisimplicity assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000
variable {k : Type} [Field k] {t : k}

instance rowsBraided : (rows t).Braided := by unfold rows; infer_instance

variable [CharZero k]

theorem row_trace_eq_close {X : Row t} (f : X ⟶ X) :
    ((symmetricRibbon (Row t)).trace f).asHom = close t f • 𝟙 (𝟙_ (Row t)) := by
  rw [RibbonStructure.trace_eq_closure_of_pairing _ (rowPairing X)]
  change _ ≫ (f ≫ 𝟙 X) ▷ X ≫ _ = _
  rw [Category.comp_id,row_closure]

local notation "R" => symmetricRibbon (DeligneRep t)

theorem trace_on_row {X : Row t} (g : (rows t).obj X ⟶ (rows t).obj X) :
    ((R).trace g).asHom = envelopeTrace _ g • 𝟙 (𝟙_ (DeligneRep t)) := by
  obtain ⟨f,rfl⟩ := (rows t).map_surjective g
  rw [envelopeTrace_rows,trace_map,
    RibbonStructure.trace_braided (symmetricRibbon (Row t)) (R) (rows t) f ((rows t).map_id X),
    row_trace_eq_close,(rows t).map_smul,(rows t).map_id,Linear.smul_comp,Category.id_comp,
    Linear.comp_smul,Functor.Monoidal.ε_η]

theorem envelopeTrace_eq_trace {V : DeligneRep t} (f : V ⟶ V) :
    ((R).trace f).asHom = envelopeTrace V f • 𝟙 (𝟙_ (DeligneRep t)) := by
  obtain ⟨a,b,h⟩ := row_resolution V
  change (R).traceLinear k V f = _
  rw [← Category.comp_id f,← h,Preadditive.comp_sum,map_sum,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change ((R).trace (f ≫ a i ≫ b i)).asHom = _
  rw [← Category.assoc,RibbonStructure.trace_cyclic,envelopeTrace_cyclic,trace_on_row]

theorem dimension_eq_trace (V : DeligneRep t) :
    ((R).trace (𝟙 V)).asHom = dimension V • 𝟙 (𝟙_ (DeligneRep t)) :=
  envelopeTrace_eq_trace _

end CatLib.PartitionDiagram
