/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:14:59 +08:00
-/
module

public import CatLib.Models.RepS3.Category
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.Models.RepS3.RibbonChoices

/-! # Comparison with genuine S₃ representations

The standard symmetry and identity twist on finite-dimensional complex
representations identify the representative with both phases trivial.
Forgetting the braiding characterizes its entire tensor class by the
existence of a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory TensorCategory RibbonStructure
open scoped FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000

local instance : Fintype G := fintypePerm

/-- The based-ring identification defined by the three characters. -/
def repMarking : Marking (FDRep ℂ G) :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .repS3)
    (FDRep ℂ G) numbering category_table).identification

theorem repMarking_indices : repMarking.indices = numbering := rfl

@[simp] theorem rep_exchange : repMarking.exchangeParameter = trivial :=
  repMarking.symmetric_iff.mp SymmetricCategory.symmetry

@[simp] theorem rep_parameter : repMarking.parameter = trivial := repMarking.untwisted

theorem rep_ribbon :
    EquivalentOver ℂ (symmetricRibbon (FDRep ℂ G)) (modelRibbon trivial) :=
  (repMarking.ribbon_iff _ _).mpr rep_exchange

theorem rep_braidings : Nat.card (BraidedCategory (FDRep ℂ G)) = 3 := by
  rw [repMarking.card_braidings,rep_parameter,ite_eq_left rfl]

theorem rep_ribbonChoices : Nat.card (RibbonChoices (FDRep ℂ G)) = 3 := by
  rw [repMarking.card_ribbonChoices,rep_parameter,ite_eq_left rfl]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

include Q in
/-- A tensor category of this type admits a braiding exactly when it
is tensor equivalent to the ordinary representation category. -/
theorem Marking.rep_iff :
    IsTensorEquivalent ℂ C (FDRep ℂ G) ↔ Nonempty (BraidedCategory C) := by
  rw [Q.tensor_iff_parameter repMarking,rep_parameter,Q.braidable_iff]

/-- The equivalence may be chosen to carry the simple representatives
to the explicit trivial, standard and sign matrix representations. -/
theorem Marking.rep_equivalence (u : Q.parameter = trivial) :
    ∃ E : C ≌ FDRep ℂ G, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (Q.indices i).rep ≅ rep i) := by
  obtain ⟨E,l,m,h⟩ := (Q.based_iff_parameter repMarking).mpr (u.trans rep_parameter.symm)
  exact ⟨E,l,m,fun i => ⟨(h i).some ≪≫ SimpleClass.repOfIso (rep i)⟩⟩

include Q in
theorem Marking.symmetric_rep_iff [BraidedCategory C] :
    Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) ↔ ∀ X Y : C, Centralizes X Y := by
  rw [Q.braided_iff_parameter repMarking,rep_exchange,Q.symmetric_iff]

theorem tensorModel_rep_iff (z : Phase) :
    IsTensorEquivalent ℂ (TensorModel z) (FDRep ℂ G) ↔ z = trivial :=
  ((tensorMarking z).rep_iff).trans (tensorModel_braidable_iff z)

theorem braidedModel_rep_iff (z : Phase) :
    Nonempty (LinearBraidedEquivalence ℂ (BraidedModel z) (FDRep ℂ G)) ↔ z = trivial :=
  ((braidedMarking z).symmetric_rep_iff).trans (symmetric_iff z)

end CatLib.RepS3
