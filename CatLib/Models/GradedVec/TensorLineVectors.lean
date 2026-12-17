/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:37:37 +08:00
-/
module

public import CatLib.Models.GradedVec.LineVectors
public import CatLib.Models.GradedVec.Twist.Gauge

/-! # Testing a graded map on a tensor of homogeneous lines -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "L" => line k

omit [Group G] in
/-- Every vector in the degree-a fibre of k_a is a scalar times its basis vector. -/
theorem exists_smul_lineVector (a : G) (x : (L a).obj.obj ⟨a⟩) : ∃ r : k, x = r • lineVector a := by
  obtain ⟨r, rfl⟩ := (lineSelf k a).toLinearEquiv.symm.surjective x
  exact ⟨r, by change (lineSelf k a).inv r = _; simp [lineVector, ← map_smul]⟩

/-- Maps k_a ⊗ k_b → X agree if they agree on 1_a ⊗ 1_b. -/
theorem tensorLine_hom_ext (a b : G) {X : GradedVec k G} {f g : L a ⊗ L b ⟶ X}
    (h : let t := pureTensor (L a).obj (L b).obj rfl (lineVector a) (lineVector b)
         f.hom.app ⟨a*b⟩ t = g.hom.app ⟨a*b⟩ t) : f = g := by
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply homogeneousTensor_ext
  intro i j x y
  by_cases hi : a = i
  · subst i
    by_cases hj : b = j
    · subst j
      obtain ⟨r, rfl⟩ := exists_smul_lineVector a x
      obtain ⟨s, rfl⟩ := exists_smul_lineVector b y
      simp only [pureTensor_smul_left, pureTensor_smul_right, map_smul, h]
    · simp [@Subsingleton.elim _ (line_off k hj) y 0]
  · simp [@Subsingleton.elim _ (line_off k hi) x 0]

end CatLib.GradedVec
