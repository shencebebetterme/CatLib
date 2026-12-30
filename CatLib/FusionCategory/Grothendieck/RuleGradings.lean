/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:54:00 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.ScalarRules
public import CatLib.TensorCategory.Grothendieck.GradingTransport
public import CatLib.TensorCategory.Semisimple.Grading

/-! # Grading groups under preservation of fusion rules

A tensor equivalence preserves the fusion rules without a specified
comparison between the ground fields. A bijection preserving the
rules alone is enough to transport all gradings and their models
of the universal group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k l : Type*} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory l D]

variable (k) in
theorem composition_coeff_eq_categoryRule (i j r : SimpleClass C) :
    (compositionPositiveBasis k).coeff i j r = (categoryRule k C i j r : ℤ) := by
  rw [composition_coeff_tensor, coordinates_hom k (IsMultifusionCategory.semisimple k)]
  rfl

namespace PreservesFusionRules

variable (k l) in
/-- No linearity or common field is needed for a tensor equivalence to
preserve fusion multiplicities over algebraically closed fields. -/
theorem of_tensor_equivalence (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] :
    PreservesFusionRules k l (SimpleClass.equivOfEquivalence F.asEquivalence) := by
  intro i j r
  have eq := composition_coeff_equivalence k l F i j r
  rw [composition_coeff_eq_categoryRule, composition_coeff_eq_categoryRule] at eq
  exact_mod_cast eq.symm

variable {e : SimpleClass C ≃ SimpleClass D} (h : PreservesFusionRules k l e)
local notation "B" => compositionPositiveBasis (C := C) k
local notation "E" => compositionPositiveBasis (C := D) l

include h in
theorem composition_support (i j r : SimpleClass C) :
    (B).coeff i j r ≠ 0 ↔ (E).coeff (e i) (e j) (e r) ≠ 0 := by
  rw [composition_coeff_eq_categoryRule, composition_coeff_eq_categoryRule, h]

/-- Transport arbitrary group gradings without a lift to a tensor functor. -/
def gradingCongr (G : Type*) [Group G] :
    SemisimpleGrading k C G ≃ SemisimpleGrading l D G :=
  PositiveBasis.gradingCongr e (composition_support h) G

def universalGradingEquiv :
    semisimpleUniversalGradingGroup k C ≃* semisimpleUniversalGradingGroup l D :=
  PositiveBasis.universalGradingCongr e (composition_support h)

theorem universalGradingEquiv_degree (i : SimpleClass C) :
    universalGradingEquiv h ((semisimpleUniversalGrading k C).degree i) =
      (semisimpleUniversalGrading l D).degree (e i) :=
  PositiveBasis.universalGradingCongr_degree e (composition_support h) i

end PreservesFusionRules

theorem FusionTable.Relabels.universalGrading
    (r : FusionTable.Relabels (categoryRule k C) (categoryRule l D)) :
    Nonempty (semisimpleUniversalGradingGroup k C ≃* semisimpleUniversalGradingGroup l D) :=
  ⟨PreservesFusionRules.universalGradingEquiv r.choose_spec⟩

end CatLib
