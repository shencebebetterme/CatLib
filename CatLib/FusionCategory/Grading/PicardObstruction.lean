/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:11:12 +08:00
-/
module

public import CatLib.TensorCategory.Extension.CorrectionTorsor
public import CatLib.FusionCategory.Grading.PicardPentagon
public import CatLib.FusionCategory.Grading.PicardRatio
public import CatLib.FusionCategory.Grading.PicardRealization

/-!
# The fourth obstruction of a multiplication system

For universal products `M_g ⊠ M_h ≃ M_(gh)` that admit balanced
reassociations, `O₄` depends only on the products. Over an algebraically
closed field and for finite `G`, its vanishing is equivalent to realization
in a faithfully graded fusion category. The neutral marking, the component
equivalences and the product comparisons are all constructed.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Theorems 8.8 and 8.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory TensorReassociation.GradedStructure
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- Associativity of the system of products up to balanced natural
isomorphism, with no pentagon condition. -/
def HasReassociation : Prop := ∃ a : P.Reassociation, P.CompatibleReassociation a

/-- The fourth class of the chosen binary products. -/
def obstruction₄ (w : P.HasReassociation) :
    groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  w.choose_spec.hasDefect.obstruction₄

variable {P} {a : P.Reassociation}

theorem CompatibleReassociation.hasReassociation (h : P.CompatibleReassociation a) :
    P.HasReassociation := ⟨a,h⟩

/-- The class can be evaluated on any compatible reassociation. -/
theorem obstruction₄_eq (w : P.HasReassociation) (h : P.CompatibleReassociation a) :
    P.obstruction₄ w = h.hasDefect.obstruction₄ :=
  h.class_eq w.choose_spec h.hasDefect w.choose_spec.hasDefect

/-- Vanishing is equivalent to solvability of the pentagon on each
chosen system of balanced comparisons. -/
theorem obstruction₄_eq_zero_iff_correction (w : P.HasReassociation)
    (h : P.CompatibleReassociation a) :
    P.obstruction₄ w = 0 ↔ Nonempty (P.homogeneousGrading a).Correction := by
  rw [obstruction₄_eq w h, h.hasDefect.nonempty_correction_iff]

/-- Correct the actual reassociation by a cochain when the obstruction vanishes. -/
def CompatibleReassociation.correction (h : P.CompatibleReassociation a)
    (v : P.obstruction₄ h.hasReassociation = 0) : (P.homogeneousGrading a).Correction :=
  Classical.choice ((obstruction₄_eq_zero_iff_correction h.hasReassociation h).mp v)

/-- The resulting corrections, up to scalar tensorators, form an `H³` torsor. -/
@[instance_reducible] def CompatibleReassociation.correctionTorsor
    (h : P.CompatibleReassociation a) (v : P.obstruction₄ h.hasReassociation = 0) :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (Correction.Classes (P.homogeneousGrading a)) :=
  (h.correction v).torsor

variable [IsAlgClosed k] [Finite G]

/-- A given multiplication is realizable by a faithfully graded fusion
category iff its fourth obstruction vanishes. The maps of the realization
must intertwine actual tensor products and reassociations. -/
theorem obstruction₄_eq_zero_iff (w : P.HasReassociation) (h : P.CompatibleReassociation a) :
    P.obstruction₄ w = 0 ↔ ∃ s, Nonempty ((P.homogeneousGrading a).FusionRealization s) :=
  (congrArg (· = 0) (obstruction₄_eq w h)).to_iff.trans
    (h.obstruction₄_eq_zero_iff_realizable h.hasDefect)

/-- The extension from vanishing of `O₄`, with no ambient category, neutral
identification or pentagon defect supplied by the caller. -/
abbrev extension (w : P.HasReassociation) (v : P.obstruction₄ w = 0) :=
  w.choose_spec.system (w.choose_spec.correction v)

/-- Its strongly monoidal neutral marking `B ≌ C₁`. -/
abbrev extensionMarking (w : P.HasReassociation) (v : P.obstruction₄ w = 0) :
    B ≌ (extension w v).grading.Component 1 :=
  w.choose_spec.marking (w.choose_spec.correction v)

/-- Its component equivalences `M_g ≌ C_g`. -/
abbrev extensionComponent (w : P.HasReassociation) (v : P.obstruction₄ w = 0) (g : G) :
    (P.piece g).carrier ≌ (extension w v).grading.Component g :=
  w.choose_spec.component (w.choose_spec.correction v) g

end CatLib.PicardMultiplication
