/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:36:21 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Cocycles
public import CatLib.FusionCategory.Pointed.RibbonIsometry
public import CatLib.Models.GradedVec.Twist.SignedRibbon
import CatLib.Modular.MugerCriterion

/-! # Low-rank pointed modular categories, up to braided and ribbon equivalence

Every row is realized on twisted graded spaces, with the indicated self-braiding
and a separately chosen sign character. The completeness statements apply to
abstract categories with arbitrary object and morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open CategoryTheory MonoidalCategory FusionCenter PointedBraiding AbelianThreeCocycle
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- On an explicit graded model the sign obtained from pivotal dimensions
is the character used to modify the ribbon structure. -/
theorem signed_dimension {G : Type} [CommGroup G] [Fintype G] (v : cocycles G ℂˣ)
    (χ : G →* ℂˣ) (hχ : ∀ x, χ x ^ 2 = 1) (g : G) :
    dimensionSign (C := RibbonModel v) ℂ (x := RibbonModel.line v) (line_groupOfSimples v)
      (RibbonModel.signedRibbon v χ hχ) g = χ g := by
  apply Units.ext
  rw [dimensionSign_apply, ← ribbonTrace_id_eq_pivotalDimension]
  exact RibbonModel.signedRibbon_dimension_line _ _ _ _

namespace Label

/-- An explicit braided pointed fusion category for the row. -/
abbrev Model (a : Label) := RibbonModel a.cocycle

/-- The generating homogeneous lines of the model. -/
abbrev line (a : Label) : a.1.G → a.Model := RibbonModel.line a.cocycle

theorem groupOfSimples (a : Label) : TensorCategory.IsGroupOfSimples a.line :=
  line_groupOfSimples a.cocycle

theorem self (a : Label) (x : a.1.G) :
    (β_ (a.line x) (a.line x)).hom = (a.form.q x : ℂ) • 𝟙 _ := by
  rw [← a.cocycle_self]
  exact self_line a.cocycle x

theorem rank_model (a : Label) : Nat.card (SimpleClass a.Model) = a.rank :=
  (Nat.card_congr (RibbonModel.labels a.cocycle).symm).trans a.1.card

theorem nondegenerate (a : Label) : IsMugerNondegenerate a.Model := by
  let := BraidedFusionCategory.ofExisting ℂ a.Model
  exact (RibbonModel.ribbon a.cocycle).isModular_iff_isMugerNondegenerate.mp
    (RibbonModel.isModular _ a.cocycle_metric)

end Label

namespace RibbonLabel

/-- The same braided category with its prescribed choice of dimension signs. -/
def ribbon (a : RibbonLabel) : RibbonStructure a.label.Model :=
  RibbonModel.signedRibbon a.label.cocycle a.sign a.sign_sq

theorem modular (a : RibbonLabel) : a.ribbon.IsModular ℂ :=
  RibbonModel.signedRibbon_isModular _ a.sign a.sign_sq a.label.cocycle_metric

theorem dimension (a : RibbonLabel) (g : a.1.G) :
    dimensionSign ℂ a.label.groupOfSimples a.ribbon g = a.sign g :=
  signed_dimension a.label.cocycle a.sign a.sign_sq g

theorem twist (a : RibbonLabel) (g : a.1.G) : a.ribbon.θ.hom.app (a.label.line g) =
    ((a.sign g : ℂ) * a.label.form.q g) • 𝟙 (a.label.line g) := by
  rw [← a.label.cocycle_self]
  exact RibbonModel.signedRibbon_twist_line _ _ _ _

theorem sMatrix (a : RibbonLabel) (x y : a.1.G) :
    a.ribbon.sMatrix ℂ (RibbonModel.labels a.label.cocycle x)
      (RibbonModel.labels a.label.cocycle y) =
      (a.sign x : ℂ) * a.sign y * a.label.form.pointedS x y := by
  rw [ribbon, RibbonModel.signedRibbon_sMatrix]
  have he : (Laws.preMetricForm a.label.cocycle.property).q = a.label.form.q :=
    funext a.label.cocycle_self
  rw [PreMetricForm.pointedS, he]
  rfl

end RibbonLabel

section Recognition

variable (C : Type*) [Category* C] [PointedFusionCategory ℂ C] [BraidedCategory C]

omit [BraidedCategory C] in
theorem card_units : Nat.card (Skeleton C)ˣ = Nat.card (SimpleClass C) := by
  let := FusionCategory.simpleUnit (k := ℂ) (C := C)
  exact Nat.card_congr (simpleClassEquivTensorUnits
    (inferInstance : PointedTensorCategory ℂ C).pointed).symm

/-- A table test on the group of simples, with no choice of grading on the input. -/
theorem Label.braided_iff (a : Label) :
    letI := finiteUnits ℂ C
    Nonempty (LinearBraidedEquivalence ℂ a.Model C) ↔ a.Describes (fusionForm ℂ C) := by
  let := finiteUnits ℂ C
  exact braided_equivalent_iff_simple_isometry ℂ a.groupOfSimples (units_groupOfSimples ℂ C)
    (q := a.form.q) (q' := (fusionForm ℂ C).q) a.self (self_fusionForm ℂ C)

variable {C} (r : RibbonStructure C)

/-- Recognition of the ribbon structure tests both the braiding and the sign. -/
theorem RibbonLabel.ribbon_iff (a : RibbonLabel) :
    letI := finiteUnits ℂ C
    RibbonStructure.EquivalentOver ℂ a.ribbon r ↔
      a.Describes (fusionForm ℂ C) (dimensionSign ℂ (units_groupOfSimples ℂ C) r) := by
  let := finiteUnits ℂ C
  rw [ribbon_equivalent_iff_isometry ℂ a.label.groupOfSimples a.ribbon
    (units_groupOfSimples ℂ C) r (q := a.label.form.q) (q' := (fusionForm ℂ C).q)
    a.label.self (self_fusionForm ℂ C)]
  simp only [a.dimension, RibbonLabel.Describes]
  exact Iff.rfl

theorem Label.unique {a b : Label}
    (ha : Nonempty (LinearBraidedEquivalence ℂ a.Model C))
    (hb : Nonempty (LinearBraidedEquivalence ℂ b.Model C)) : a = b := by
  let := finiteUnits ℂ C
  exact ((a.braided_iff C).mp ha).unique ((b.braided_iff C).mp hb)

theorem RibbonLabel.unique {a b : RibbonLabel}
    (ha : RibbonStructure.EquivalentOver ℂ a.ribbon r)
    (hb : RibbonStructure.EquivalentOver ℂ b.ribbon r) : a = b := by
  let := finiteUnits ℂ C
  exact ((a.ribbon_iff r).mp ha).unique ((b.ribbon_iff r).mp hb)

/-- Distinct rows of self-braidings give inequivalent braided categories. -/
theorem Label.braided_iff_eq (a b : Label) :
    Nonempty (LinearBraidedEquivalence ℂ a.Model b.Model) ↔ a = b :=
  ⟨fun h => unique h ⟨LinearBraidedEquivalence.refl⟩,
    by rintro rfl; exact ⟨LinearBraidedEquivalence.refl⟩⟩

/-- Distinct signed rows give inequivalent ribbon categories. -/
theorem RibbonLabel.ribbon_iff_eq (a b : RibbonLabel) :
    RibbonStructure.EquivalentOver ℂ a.ribbon b.ribbon ↔ a = b :=
  ⟨fun h => unique _ h (RibbonStructure.EquivalentOver.refl ℂ _),
    by rintro rfl; exact RibbonStructure.EquivalentOver.refl ℂ _⟩

/-- Every nondegenerate pointed braided fusion category of rank two through
five admits a unique model, with no choice of twist needed. -/
theorem braided_classification (nd : IsMugerNondegenerate C)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : Label, Nonempty (LinearBraidedEquivalence ℂ a.Model C) := by
  let := finiteUnits ℂ C
  rw [← card_units C] at lo hi
  obtain ⟨a,d,_⟩ := Label.existsUnique (fusionForm ℂ C) ((metric_iff_muger ℂ C).mpr nd) lo hi
  have h := (a.braided_iff C).mpr d
  exact ⟨a,h,fun _ h' => Label.unique h' h⟩

/-- Every pointed modular category of rank two through five admits a unique
signed row, even when ribbon dimensions are negative. -/
theorem ribbon_classification (hm : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : RibbonLabel, RibbonStructure.EquivalentOver ℂ a.ribbon r := by
  let := finiteUnits ℂ C
  let := BraidedFusionCategory.ofExisting ℂ C
  rw [← card_units C] at lo hi
  obtain ⟨a,d,_⟩ := RibbonLabel.existsUnique (fusionForm ℂ C)
    (dimensionSign ℂ (units_groupOfSimples ℂ C) r)
    (dimensionSign_sq ℂ _ _) ((metric_iff_muger ℂ C).mpr
      (r.isModular_iff_isMugerNondegenerate.mp hm)) lo hi
  have h := (a.ribbon_iff r).mpr d
  exact ⟨a,h,fun _ h' => RibbonLabel.unique r h' h⟩

end Recognition

end CatLib.LowRankPointed
