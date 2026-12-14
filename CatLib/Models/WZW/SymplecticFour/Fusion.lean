module

public import CatLib.Models.WZW.SymplecticFour.Comparison
public import CatLib.Models.WZW.AllTypes
public import CatLib.Models.WZW.SymplecticFour.Steps
public import CatLib.Modular.WZW.TypeCVectorClosure
public import CatLib.FusionCategory.Pointed.Rank

/-! # Vector fusion at level four for `sp₆`

The minuscule rule computes the vector graph of the quantum-group
category. Its Frobenius–Perron dimensions form the positive eigenvector
normalized to one at the vacuum.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The WZW modular tensor category at type `C₃`, level four. -/
abbrev S := W (.C 3) 4

/-- The simple classes in their Dynkin labels. -/
abbrev labels : Label ≃ SimpleClass S := (quantumModel (.C 3) 4).labels

/-- The vector representation, corresponding to one box. -/
def vector : Label := TypeC.exterior (by decide) (by decide) 1

/-- The class of the full rectangle. -/
def J : SimpleClass S := labels rectangle

theorem labels_empty : labels empty = fusionUnitClass ℂ := quantumModel_labels_vacuum (.C 3) 4

theorem J_ne_unit : J ≠ fusionUnitClass ℂ := by
  rw [← labels_empty]
  exact labels.injective.ne (show rectangle ≠ empty by decide)

private theorem model_finrank (t : DynkinType) (k : ℕ) (a b c : Weight t k) :
    let e := (quantumModel t k).labels
    (Module.finrank ℂ ((e c).rep ⟶ (e a).rep ⊗ (e b).rep) : ℂ) = t.verlinde k a b c :=
  (t.categorical_verlinde k (RibbonCategory.ribbon (C := W t k))
    (quantumModel t k).labels (quantumModel_labels_vacuum t k) _
    (fun i j => congrFun (congrFun (quantumModel_normalizedS t k) i) j) a b c).symm

/-- The multiplicity in `V ⊗ X` is one for each addition or removal of
a box and zero otherwise. -/
theorem vector_fusion (a b : Label) :
    Module.finrank ℂ ((labels b).rep ⟶ (labels vector).rep ⊗ (labels a).rep) =
      if Adj a b then 1 else 0 := by
  unfold labels
  apply Nat.cast_injective (R := ℂ)
  refine Eq.trans (model_finrank (.C 3) 4 vector a b) ?_
  refine (TypeC.vector_verlinde (n := 3) (k := 4) (by decide) (by decide) a b).trans ?_
  simp only [step_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The positive vector steps alone reach every diagram. -/
theorem connected (P : Label → Prop) (unit : P empty)
    (step : ∀ a b, Adj a b → P a → P b) (a : Label) : P a :=
  TypeC.vector_induction (n := 3) (k := 4) (by decide) (P := P) unit
    (fun i j l he => step i j ((step_iff i j).mp ⟨(true,l), he⟩)) a

/-- FP dimension in the Dynkin coordinates of the quantum-group model. -/
def dim (a : Label) : ℝ := fusionFPDim ℂ (labels a).rep

theorem dim_pos (a : Label) : 0 < dim a := fusionFPDim_rep_pos ℂ _

theorem dim_empty : dim empty = 1 := by
  rw [dim, labels_empty, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit]

theorem dim_vector (a : Label) : ∑ b ∈ neighbors a, dim b = dim vector * dim a := by
  let := Fintype.ofEquiv Label labels
  unfold dim
  rw [← fusionFPDim_tensor, fusionFPDim_sum_simples, ← Equiv.sum_comp labels]
  simp [neighbors, Finset.sum_filter, vector_fusion]

theorem dim_flip (a : Label) : dim (flip a) = dim a :=
  eigenvector_flip dim_pos dim_vector connected a

theorem J_fpDim : fusionFPDim ℂ J.rep = 1 := by
  change dim rectangle = 1
  rw [← flip_empty, dim_flip, dim_empty]

/-- Every simple object outside the two corners has dimension greater than two. -/
theorem two_lt_fpDim (i : SimpleClass S) (h0 : i ≠ fusionUnitClass ℂ) (hJ : i ≠ J) :
    2 < fusionFPDim ℂ i.rep := by
  obtain ⟨a, rfl⟩ := labels.surjective i
  exact two_lt_of_eigenvector dim_pos dim_vector dim_empty J_fpDim a
    (fun e => h0 ((congrArg labels e).trans labels_empty)) (fun e => hJ (congrArg labels e))

theorem J_invertible : IsTensorInvertible J.rep :=
  tensorInvertible_of_fusionFPDim_sq ℂ J (by rw [J_fpDim, one_pow])

end CatLib.WZW.SymplecticFour
