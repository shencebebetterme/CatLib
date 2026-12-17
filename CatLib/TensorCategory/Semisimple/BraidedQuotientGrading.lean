/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:50:53 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GradingClassification
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Faithful abelian gradings with prescribed neutral subcategory

In a braided semisimple tensor category every subgroup of the universal
grading group is normal. A subcategory containing the adjoint therefore
occurs as the neutral component, uniquely up to an isomorphism of groups
preserving every degree. No finite-rank hypothesis is used.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe v
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)
local notation "B" => semisimpleBasedRingData k ss
local notation "unit" => semisimpleBasedRingData_isUnital k ss

include ss in
/-- All faithful gradings of a braided category have abelian grading group. -/
theorem SemisimpleGrading.isMulCommutative {G : Type*} [Group G] (q : SemisimpleGrading k C G)
    (faithful : Function.Surjective q.degree) : IsMulCommutative G := by
  apply (B).faithfulGrading_isMulCommutative unit q faithful
  intro i j
  change compositionBasis k i * compositionBasis k j = compositionBasis k j * compositionBasis k i
  rw [compositionBasis_apply,compositionBasis_apply,← of_tensor,← of_tensor]
  exact of_iso (β_ i.rep j.rep)

/-- A faithful grading with the named neutral component, together with
its uniqueness up to grading equivalence. -/
def HasUniqueAbelianGrading (P : ObjectProperty C) : Prop :=
    ∃ q : (B).FaithfulGrading, IsMulCommutative q.G ∧ SemisimpleGrading.component k q.grading 1 = P ∧
      ∀ {G : Type v} [Group G] (d : SemisimpleGrading k C G), Function.Surjective d.degree →
      SemisimpleGrading.component k d 1 = P →
      q.grading.Equivalent (B).toPositiveBasis d

/-- The section of EGNO 4.14.8 needed for the neutral component of
a centralizer in EGNO 9.14.13. The uniqueness compares arbitrary
grading groups, including those in a different universe. -/
theorem exists_unique_faithful_abelian_grading (D : TensorSerreOverAdjoint C) :
    HasUniqueAbelianGrading.{v} k ss D.val := by
  let := (semisimpleUniversalGrading k C).isMulCommutative k ss ((B).universalGrading_faithful unit)
  let H := gradingSubcategoryOrderIso k ss D
  let T : NormalTensorSerreOverAdjoint k ss := ⟨D, inferInstanceAs H.Normal⟩
  let q := (B).quotientGrading unit ⟨H,T.property⟩
  have neutral : SemisimpleGrading.component k q.grading 1 = D.val := by
    have eq := congrArg (fun Z : NormalTensorSerreOverAdjoint k ss => Z.val.val)
      ((faithfulGradingClassification k ss).apply_symm_apply T)
    rw [faithfulGradingClassification_symm,faithfulGradingClassification_neutral] at eq
    exact eq
  refine ⟨q,SemisimpleGrading.isMulCommutative k ss q.grading q.faithful,neutral,?_⟩
  intro G _ d faithful eq
  apply (q.grading.equivalent_iff_ker_eq (B).toPositiveBasis d q.faithful faithful).mpr
  ext g
  obtain ⟨i,rfl⟩ := (B).universalGrading_faithful unit g
  simp only [MonoidHom.mem_ker, PositiveBasis.Grading.lift_degree]
  rw [← SemisimpleGrading.component_rep_iff k q.grading,← SemisimpleGrading.component_rep_iff k d,neutral,eq]

end CatLib

