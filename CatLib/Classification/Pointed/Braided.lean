/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:10:38 +08:00
-/
module

public import CatLib.Classification.Pointed.PreMetric
public import CatLib.Classification.Modular.Pointed.Models
import CatLib.Modular.MugerCriterion
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # Braided and ribbon equivalence of all low-rank pointed categories

No nondegeneracy or sign condition is imposed. The extra rows cover all
degenerate braidings, with the nondegenerate rows retained in their original
order. The metric cutoff detects modularity of any input ribbon.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem Table.Describes.metric_iff {G H : Type*} [CommGroup G] [CommGroup H]
    [Finite H] {n : ℕ} [NeZero n] {t : Table G n} {Q : PreMetricForm ℂ H}
    {χ : H →* ℂˣ} {e : G ≃* H} (d : t.Describes Q χ e) :
    Q.IsMetric ↔ t.Nondegenerate := by
  refine ⟨fun h => (d.valid h).2,fun h x hx => ?_⟩
  obtain ⟨g,rfl⟩ := e.surjective x
  have hg : g = 1 := h g fun y => root_injective (by
    rw [root_zero, ← d.polarization, hx])
  rw [hg,map_one]

namespace Shape

variable (s : Shape)

def preForm (i : Fin s.braidedCount) : PreMetricForm ℂ s.G :=
  (s.preTable_coherent ⟨i,0⟩).form

def preSign (a : s.Signed) : s.G →* ℂˣ := (s.preTable_coherent a).character

theorem preSign_sq (a : s.Signed) (g : s.G) : s.preSign a g ^ 2 = 1 :=
  (s.preTable_coherent a).character_sq g

def preCocycle (i : Fin s.braidedCount) : cocycles s.G ℂˣ :=
  s.cocycle (s.preForm i).toQuadraticForm

theorem preCocycle_self (i : Fin s.braidedCount) (g : s.G) :
    (s.preCocycle i).val.2 g g = (s.preForm i).q g :=
  s.cocycle_self _ g

/-- A concrete braided model for each form. -/
abbrev BraidedModel (i : Fin s.braidedCount) := RibbonModel (s.preCocycle i)

abbrev preLine (i : Fin s.braidedCount) : s.G → s.BraidedModel i :=
  RibbonModel.line (s.preCocycle i)

theorem preGroup (i : Fin s.braidedCount) : TensorCategory.IsGroupOfSimples (s.preLine i) :=
  line_groupOfSimples _

theorem preSelf (i : Fin s.braidedCount) (x : s.G) :
    (β_ (s.preLine i x) (s.preLine i x)).hom = ((s.preForm i).q x : ℂ) • 𝟙 _ := by
  rw [← s.preCocycle_self]
  exact self_line _ _

def preRibbon (a : s.Signed) : RibbonStructure (s.BraidedModel a.1) :=
  RibbonModel.signedRibbon _ (s.preSign a) (s.preSign_sq a)

theorem preDimension (a : s.Signed) (g : s.G) :
    dimensionSign ℂ (s.preGroup a.1) (s.preRibbon a) g = s.preSign a g :=
  signed_dimension _ _ _ g

section Recognition

variable (C : Type*) [Category* C] [PointedFusionCategory ℂ C] [BraidedCategory C]

theorem preBraided_iff (i : Fin s.braidedCount) :
    letI := finiteUnits ℂ C
    Nonempty (LinearBraidedEquivalence ℂ (s.BraidedModel i) C) ↔
      ∃ e : s.G ≃* (Skeleton C)ˣ, (s.preTable ⟨i,0⟩).Describes (fusionForm ℂ C) 1 e := by
  let := finiteUnits ℂ C
  rw [braided_equivalent_iff_simple_isometry ℂ (s.preGroup i)
    (units_groupOfSimples ℂ C) (q := (s.preForm i).q) (q' := (fusionForm ℂ C).q)
    (s.preSelf i) (self_fusionForm ℂ C)]
  simp only [Table.Describes, s.preTable_positive, root_zero, MonoidHom.one_apply,
    implies_true, and_true]
  exact Iff.rfl

theorem preRibbon_iff (r : RibbonStructure C) (a : s.Signed) :
    letI := finiteUnits ℂ C
    RibbonStructure.EquivalentOver ℂ (s.preRibbon a) r ↔
      ∃ e : s.G ≃* (Skeleton C)ˣ, (s.preTable a).Describes (fusionForm ℂ C)
        (dimensionSign ℂ (units_groupOfSimples ℂ C) r) e := by
  let := finiteUnits ℂ C
  rw [ribbon_equivalent_iff_isometry ℂ (s.preGroup a.1) (s.preRibbon a)
    (units_groupOfSimples ℂ C) r (q := (s.preForm a.1).q) (q' := (fusionForm ℂ C).q)
    (s.preSelf a.1) (self_fusionForm ℂ C)]
  simp only [s.preDimension]
  refine exists_congr fun e => and_congr ?_ Iff.rfl
  exact forall_congr' fun x => iff_of_eq
    (congrArg ((fusionForm ℂ C).q (e x) = ·) (congrArg root (s.preTable_q a x).symm))

/-- Recognize a braiding on the group of simple classes, with the
automorphisms of that group allowed to permute the labels. -/
theorem preBraided_classification (f : s.G ≃* (Skeleton C)ˣ) :
    ∃! i, Nonempty (LinearBraidedEquivalence ℂ (s.BraidedModel i) C) := by
  let := finiteUnits ℂ C
  obtain ⟨a,⟨e,h⟩,u⟩ :=
    s.preMetric_classification f (fusionForm ℂ C) 1 (by simp)
  refine ⟨a.1,(s.preBraided_iff C _).mpr ⟨e,?_,?_⟩,?_⟩
  · intro g
    rw [h.1,s.preTable_q a]
  · simp [s.preTable_positive]
  · intro i hi
    exact congrArg Sigma.fst (u ⟨i,0⟩ ((s.preBraided_iff C i).mp hi))

theorem preRibbon_classification (r : RibbonStructure C) (f : s.G ≃* (Skeleton C)ˣ) :
    ∃! a, RibbonStructure.EquivalentOver ℂ (s.preRibbon a) r := by
  let := finiteUnits ℂ C
  simp_rw [s.preRibbon_iff C r]
  exact s.preMetric_classification f (fusionForm ℂ C)
    (dimensionSign ℂ (units_groupOfSimples ℂ C) r) (dimensionSign_sq ℂ _ _)

/-- The initial block is exactly the block with trivial Müger center. -/
theorem preNondegenerate_iff {i : Fin s.braidedCount}
    (h : Nonempty (LinearBraidedEquivalence ℂ (s.BraidedModel i) C)) :
    IsMugerNondegenerate C ↔ i.val < s.formCount := by
  let := finiteUnits ℂ C
  obtain ⟨e,d⟩ := (s.preBraided_iff C i).mp h
  exact (metric_iff_muger ℂ C).symm.trans (d.metric_iff.trans (s.preTable_nondegenerate _))

theorem preModular_iff (r : RibbonStructure C) {a : s.Signed}
    (h : RibbonStructure.EquivalentOver ℂ (s.preRibbon a) r) :
    r.IsModular ℂ ↔ a.1.val < s.formCount := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact r.isModular_iff_isMugerNondegenerate.trans (s.preNondegenerate_iff C h.nonempty)

end Recognition
end Shape
end CatLib.LowRankPointed
