/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:51:43 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GradingSupport
public import CatLib.FusionRing.Grading.FaithfulClasses

/-! # Subcategories and faithful gradings of a semisimple tensor category

EGNO 4.14.7–8. A subcategory containing the adjoint subcategory contains
every homogeneous component that it meets in a nonzero object. The quotient
by the resulting subgroup is the universal grading trivial on that
subcategory, provided the subgroup is normal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GrothendieckRing

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)

/-- The full subcategory of objects whose simple constituents have degree `g`. -/
def SemisimpleGrading.component {G : Type*} [Group G] (d : SemisimpleGrading k C G)
    (g : G) : ObjectProperty C :=
  simpleSupport {i | d.degree i = g}

omit [IsAlgClosed k] in
@[simp] theorem SemisimpleGrading.component_rep_iff {G : Type*} [Group G]
    (d : SemisimpleGrading k C G) (g : G) (i : SimpleClass C) :
    SemisimpleGrading.component k d g i.rep ↔ d.degree i = g :=
  simpleSupport.rep_iff _ i

include ss in
/-- Homogeneous objects multiply in the prescribed order. -/
theorem SemisimpleGrading.component_tensor {G : Type*} [Group G] (d : SemisimpleGrading k C G)
    {g h : G} {X Y : C} (hx : SemisimpleGrading.component k d g X)
    (hy : SemisimpleGrading.component k d h Y) :
    SemisimpleGrading.component k d (g * h) (X ⊗ Y) := by
  refine simpleSupport.tensor_of_reps (ss X) (ss Y) hx hy ?_
  intro i hi j hj l hl
  exact (d.mul_degree i j l ((composition_coeff_ne_zero_iff k ss i j l).mpr hl)).trans
    (congrArg₂ (· * ·) hi hj)

local notation "B" => semisimpleBasedRingData k ss
local notation "hu" => semisimpleBasedRingData_isUnital k ss
local notation "U" => semisimpleUniversalGradingGroup k C

include ss in
/-- The neutral component of the universal grading is the adjoint subcategory. -/
theorem semisimpleUniversalGrading_neutral :
    SemisimpleGrading.component k (semisimpleUniversalGrading k C) 1 =
      adjointSubcategory (⊤ : ObjectProperty C) := by
  rw [semisimple_adjointSubcategory_top k ss]
  apply congrArg simpleSupport
  ext i
  exact (B).universalDegree_eq_one_iff hu i

/-- EGNO 4.14.7. A Serre tensor subcategory above the adjoint subcategory
is determined by the subgroup of degrees of its simple objects. -/
def gradingSubcategoryOrderIso : TensorSerreOverAdjoint C ≃o Subgroup U :=
  (gradingSupportOrderIso k ss).trans ((B).gradingSubgroupOrderIso hu)

theorem mem_gradingSubcategoryOrderIso (D : TensorSerreOverAdjoint C) (g : U) :
    g ∈ gradingSubcategoryOrderIso k ss D ↔
      ∃ i : SimpleClass C, D.val i.rep ∧ (semisimpleUniversalGrading k C).degree i = g :=
  Iff.rfl

/-- The inverse takes all finite sums of simples with degrees in the subgroup. -/
@[simp] theorem gradingSubcategoryOrderIso_symm_val (H : Subgroup U) :
    ((gradingSubcategoryOrderIso k ss).symm H).val =
      simpleSupport {i | (semisimpleUniversalGrading k C).degree i ∈ H} := rfl

/-- A subcategory above the adjoint subcategory contains the entire component
of any degree that occurs in it. -/
theorem mem_gradingSubcategoryOrderIso_iff (D : TensorSerreOverAdjoint C) (i : SimpleClass C) :
    (semisimpleUniversalGrading k C).degree i ∈ gradingSubcategoryOrderIso k ss D ↔
      D.val i.rep := by
  constructor
  · rintro ⟨j, hj, e⟩
    exact (B).mem_of_universalDegree_eq hu (gradingSupportOrderIso k ss D) hj e.symm
  · exact fun hi => ⟨i, hi, rfl⟩

/-- The subcategories for which the associated subgroup is normal. -/
abbrev NormalTensorSerreOverAdjoint :=
  {D : TensorSerreOverAdjoint C // (gradingSubcategoryOrderIso k ss D).Normal}

/-- EGNO 4.14.8. Taking the neutral component classifies faithful gradings
up to isomorphism of their grading groups compatible with all degrees. -/
def faithfulGradingClassification :
    (B).FaithfulGradingClasses ≃ NormalTensorSerreOverAdjoint k ss :=
  ((B).faithfulGradingClassesEquiv hu).trans
    (Equiv.subtypeEquiv (gradingSubcategoryOrderIso k ss).toEquiv.symm (fun H => by
      exact iff_of_eq (congrArg (fun K : Subgroup U => K.Normal)
        ((gradingSubcategoryOrderIso k ss).apply_symm_apply H).symm)))

/-- The subcategory associated to a representative is its neutral component. -/
theorem faithfulGradingClassification_neutral (d : (B).FaithfulGrading) :
    (faithfulGradingClassification k ss ((B).gradingClass d)).val.val =
      SemisimpleGrading.component k d.grading 1 := by
  change simpleSupport {i | (semisimpleUniversalGrading k C).degree i ∈
    ((B).faithfulGradingClassesEquiv hu ((B).gradingClass d)).val} =
      simpleSupport {i | d.grading.degree i = 1}
  apply congrArg simpleSupport
  ext i
  exact (B).mem_faithfulGradingClassesEquiv hu d i

/-- The inverse is the grading by the quotient of the universal group. -/
@[simp] theorem faithfulGradingClassification_symm (D : NormalTensorSerreOverAdjoint k ss) :
    (faithfulGradingClassification k ss).symm D =
      (B).gradingClass ((B).quotientGrading hu
        ⟨gradingSubcategoryOrderIso k ss D.val, D.property⟩) := rfl

/-- The grading attached to `D` is universal among gradings trivial on `D`,
including gradings into groups of any size. -/
theorem quotientGrading_universal_on_subcategory (D : NormalTensorSerreOverAdjoint k ss)
    {G : Type*} [Group G] (d : SemisimpleGrading k C G)
    (trivial : D.val.val ≤ SemisimpleGrading.component k d 1) :
    let q := (B).quotientGrading hu ⟨gradingSubcategoryOrderIso k ss D.val, D.property⟩
    ∃! f : q.G →* G, ∀ i, f (q.grading.degree i) = d.degree i := by
  apply (B).quotientGrading_universal hu _ d
  intro i hi
  exact (SemisimpleGrading.component_rep_iff k d 1 i).mp
    (trivial i.rep ((mem_gradingSubcategoryOrderIso_iff k ss D.val i).mp hi))

end CatLib
