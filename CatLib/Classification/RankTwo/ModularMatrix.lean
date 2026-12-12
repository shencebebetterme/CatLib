module

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankTwo.Center.CenterClassification
public import CatLib.Modular.VerlindeOver
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # Hopf links in rank two

The vacuum row gives the two dimensions. Orthogonality forces the
remaining diagonal entry, and the rank-two categorification theorem
bounds the coefficient in the dimension equation.

See Rowell, Stong and Wang, *On classification of modular tensor
categories*, Theorem 3.1, for the corresponding modular symbols.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo
open CategoryTheory FusionCenter
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "S" => r.sMatrix ℂ

/-- In a rank-two presentation, the nonunit diagonal entry of the
unnormalized Hopf-link matrix is `S x x = -1`. -/
theorem Presentation.diagonal_of_modular (P : Presentation ℂ C) (hm : r.IsModular ℂ) :
    S P.x P.x = -1 := by
  have du : fusionDualClass ℂ u = u := by
    apply (simpleFusionMatrix_linearIndependent ℂ).injective
    rw [simpleFusionMatrix_dual, simpleFusionMatrix_unit, Matrix.transpose_one]
  have all : (Finset.univ : Finset (SimpleClass C)) = {P.x, u} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (P.labels i).symm
  have h := sMatrix_orthogonality_over ℂ r hm P.x u
  rw [du, ite_eq_right P.ne_unit, all, Finset.sum_insert (by simpa using P.ne_unit),
    Finset.sum_singleton, r.sMatrix_comm ℂ P.x u, sMatrix_vacuum_over, sMatrix_vacuum_over] at h
  have one : ribbonSimpleDimensionOver ℂ r u = 1 := by
    rw [ribbonSimpleDimensionOver, ribbonTrace_id_eq_pivotalDimension]
    exact (congrArg _ (pivotalDimension_iso _ (fusionUnitClassRepIso ℂ))).trans
      (pivotalDimension_unit _)
  rw [one,mul_one,← add_one_mul] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right
    (ribbonDimension_ne_zero_over ℂ r P.x))

/-- The matrix of a complex modular category in the order `(𝟙,X)` is
`!![1,d;d,-1]` with `d² = 1` or `d² = 1 + d`. Here `X` is the given
nonunit class and `d` is its ribbon dimension. -/
theorem modular_matrix (hm : r.IsModular ℂ) (hr : Fintype.card (SimpleClass C) = 2)
    (x : SimpleClass C) (hx : x ≠ u) :
    let d := ribbonSimpleDimensionOver ℂ r x
    S u u = 1 ∧ S u x = d ∧ S x u = d ∧ S x x = -1 ∧
      (d ^ 2 = 1 ∨ d ^ 2 = 1 + d) := by
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  obtain rfl := (P.labels x).resolve_left hx
  refine ⟨?_,sMatrix_vacuum_over ℂ r _,(r.sMatrix_comm ℂ _ _).trans (sMatrix_vacuum_over ℂ r _),
    P.diagonal_of_modular r hm,?_⟩
  · rw [sMatrix_vacuum_over, ribbonSimpleDimensionOver, ribbonTrace_id_eq_pivotalDimension]
    exact (congrArg _ (pivotalDimension_iso _ (fusionUnitClassRepIso ℂ))).trans
      (pivotalDimension_unit _)
  · have eq := P.pivotalDimension_quadratic r.toBraidingTwist.toPivotal (pivotalDimension_unit _)
    dsimp only [ribbonSimpleDimensionOver]
    rw [ribbonTrace_id_eq_pivotalDimension]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (P.coefficient_le_one hr) with e|e
    · exact Or.inl (by simpa [e] using eq)
    · exact Or.inr (by simpa [e] using eq)

end CatLib.RankTwo
