/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:37:51 +08:00
-/
module

public import CatLib.Models.Haagerup.Dimensions
public import CatLib.FusionCategory.Dimension.BimoduleGram
public import CatLib.FusionCategory.Dimension.SmallModels
public import CatLib.FusionCategory.Dimension.Numbering
public import CatLib.FusionCategory.Dimension.Morita
public import CatLib.FusionCategory.BimoduleMorita
public import CatLib.FusionCategory.BimoduleLinear
import CatLib.FusionCategory.Dimension.TensorAdjunction
import CatLib.FusionCategory.Dimension.TensorFunctor
public import CatLib.Models.RankFour.Dimensions

/-! # Four simple bimodules over the Haagerup algebra

In the basis consisting of the unit and the free bimodules on
`1, g, gρ`, four integral vectors have norm one and positive dimension.
The squared dimensions add up to the Morita invariant global dimension.
In particular this realizes a simple of dimension `(1 + √13)/2`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def index : Fin 3 → Label := ![0,1,4]
open RankFour.Model

private def coeff : Fin 4 → Fin 3 → ℤ := ![![0,0,0], ![-1,-2,1], ![1,0,0], ![0,1,0]]
private def unitCoeff : Fin 4 → ℤ := ![1,1,-1,0]

theorem free_table : ∀ i j : Fin 3, gram (index i) (index j) =
    !![2,0,1;0,1,2;1,2,6] i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,Fin.sum_univ_succ,index,weight,mult,allows,Matrix.cons_val]

private theorem gram_one (l : Fin 4) :
    (unitCoeff l)^2 + (∑ i, ∑ j, coeff l i * coeff l j *
      (Module.finrank ℂ (line (index i) ⟶ algebra.X ⊗ (line (index j) ⊗ algebra.X)) : ℤ)) +
      2 * unitCoeff l * ∑ i, coeff l i * (Module.finrank ℂ (line (index i) ⟶ algebra.X) : ℤ) = 1 := by
  simp_rw [free_pair,free_table,component]
  fin_cases l <;> norm_num [Fin.sum_univ_three,coeff,unitCoeff,index,weight,Matrix.cons_val]

private theorem dim (l : Fin 4) :
    (unitCoeff l : ℝ) + ∑ i, (coeff l i : ℝ) *
      (fusionFPDim ℂ algebra.X * fusionFPDim ℂ (line (index i))) = haagerupDims l := by
  simp_rw [algebra_dimension,fp]
  fin_cases l <;> norm_num [Fin.sum_univ_three,coeff,unitCoeff,index,dimension,haagerupDims,
    Matrix.cons_val] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem dimensions_injective : Function.Injective haagerupDims := by
  have r : 1 < Real.sqrt 13 := by norm_num [Real.lt_sqrt]
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [haagerupDims,Matrix.cons_val] at h
  all_goals linarith only [r,h]

local instance : Nonempty (SimpleClass (RightModules algebra.X)) :=
  ⟨SimpleClass.of (RightModules.regular algebra.X)⟩

theorem indecomposable :
    IsIndecomposableSemisimpleAction (C := Category) (M := RightModules algebra.X) :=
  RightModules.indecomposable_of_simple_regular algebra.X
    (RightModules.semisimple_of_fusion ℂ separable) regular_simple

/-- The four-simple Morita partner H₁. -/
abbrev H1 := Bimod algebra algebra

instance h1Fusion : FusionCategory ℂ H1 :=
  bimoduleFusion ℂ algebra separable indecomposable

private theorem dimension_sum :
    ∑ i, haagerupDims i ^ 2 = fusionGlobalFPDim (C := Category) ℂ := by
  rw [fusionGlobalFPDim_numbering ℂ labels]
  change _ = ∑ i, fusionFPDim ℂ (line i) ^ 2
  simp_rw [fp]
  norm_num [haagerupDims,dimension,Fin.sum_univ_succ,Matrix.cons_val]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem h1_dimension :
    ∑ i, haagerupDims i ^ 2 = fusionGlobalFPDim (C := H1) ℂ :=
  dimension_sum.trans ((bimoduleMoritaDual ℂ algebra separable indecomposable).globalFPDim
    (RightModules.exactAction_of_separable ℂ algebra.X separable))

section Transport

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
  (E : D ≌ Category) [E.functor.Additive] [E.functor.Linear ℂ]

private theorem transport_hom {X Y : D} {U V : Category}
    (x : E.functor.obj X ≅ U) (y : E.functor.obj Y ≅ V) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (U ⟶ V) :=
  ((LinearEquiv.ofBijective (E.functor.mapLinearMap ℂ)
    (E.fullyFaithfulFunctor.map_bijective X Y)).trans (Linear.homCongr ℂ x y)).finrank_eq

/-- The multiplicities in the transported object agree with those of `1 ⊕ ρ`. -/
theorem component_of_equivalence {A X : D} (a : E.functor.obj A ≅ algebra.X) (i : Label)
    (x : E.functor.obj X ≅ line i) :
    Module.finrank ℂ (X ⟶ A) = weight i :=
  (transport_hom E x a).trans (component i)

variable [E.functor.Monoidal]
theorem connected_of_equivalence {A : D} (a : E.functor.obj A ≅ algebra.X) :
    Module.finrank ℂ (𝟙_ D ⟶ A) = 1 := by
  let u : E.functor.obj (𝟙_ D) ≅ line 0 :=
    (Functor.Monoidal.εIso E.functor).symm ≪≫ (line_iso 0).symm
  exact (component_of_equivalence E a 0 u).trans (by decide)

/-- The free bimodule Gram matrix only depends on the object underlying
the separable algebra. Thus it also supplies the labeling after changing
the multiplication and after passing to an equivalent tensor category. -/
theorem h1_numbering_of_equivalence (A : Mon D) (sep : IsSeparableAlgebraObject A.X)
    (a : E.functor.obj A.X ≅ algebra.X) :
    letI := connectedBimoduleFusion ℂ A sep (connected_of_equivalence E a)
    ∃ e : Fin 4 ≃ SimpleClass (Bimod A A), ∀ i, fusionFPDim ℂ (e i).rep = haagerupDims i := by
  have c := connected_of_equivalence E a
  have := RightModules.simple_regular_of_finrank_one ℂ A.X
    (RightModules.semisimple_of_fusion ℂ sep _) c
  have : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep c
  let := connectedBimoduleFusion ℂ A sep c
  have total : ∑ i, haagerupDims i ^ 2 = fusionGlobalFPDim (C := Bimod A A) ℂ :=
    (dimension_sum.trans (fusionGlobalFPDim_equivalence ℂ E).symm).trans
      ((bimoduleMoritaDual ℂ A sep irr).globalFPDim (RightModules.exactAction_of_separable ℂ A.X sep))
  apply FusionCategory.exists_numbering_of_dimensions ℂ haagerupDims dimensions_injective _ total
  let X (i : Fin 3) := E.inverse.obj (line (index i))
  let x (i : Fin 3) : E.functor.obj (X i) ≅ line (index i) := E.counitIso.app _
  let t (i : Fin 3) : E.functor.obj (A.X ⊗ (X i ⊗ A.X)) ≅
      algebra.X ⊗ (line (index i) ⊗ algebra.X) :=
    (Functor.Monoidal.μIso E.functor _ _).symm ≪≫ tensorIso a
      ((Functor.Monoidal.μIso E.functor _ _).symm ≪≫ tensorIso (x i) a)
  intro i
  refine DualModuleCategory.simple_bimodule_of_free_gram ℂ A sep X (coeff i) (unitCoeff i)
    ?_ ?_ (haagerup_character.positive i)
  · simp_rw [fun j l => transport_hom E (x j) (t l), fun j => transport_hom E (x j) a]
    exact gram_one i
  · have d (j : Fin 3) : fusionFPDim ℂ (X j) = fusionFPDim ℂ (line (index j)) :=
      (fusionFPDim_monoidal ℂ E.functor _).symm.trans (fusionFPDim_iso ℂ (x j))
    have dA : fusionFPDim ℂ A.X = fusionFPDim ℂ algebra.X :=
      (fusionFPDim_monoidal ℂ E.functor _).symm.trans (fusionFPDim_iso ℂ a)
    simp_rw [d, dA]
    exact dim i

end Transport

theorem h1_numbering :
    ∃ e : Fin 4 ≃ SimpleClass H1, ∀ i, fusionFPDim ℂ (e i).rep = haagerupDims i :=
  let E : Category ≌ Category := CategoryTheory.Equivalence.refl
  letI : E.functor.Additive := inferInstanceAs (𝟭 Category).Additive
  letI : E.functor.Linear ℂ := inferInstanceAs ((𝟭 Category).Linear ℂ)
  letI : E.functor.Monoidal := inferInstanceAs (𝟭 Category).Monoidal
  h1_numbering_of_equivalence E algebra separable (Iso.refl _)

theorem realized : FusionCategory.Realizes ((1+Real.sqrt 13)/2) := by
  obtain ⟨e,he⟩ := h1_numbering
  exact ⟨H1,inferInstance,h1Fusion,e 1,he 1⟩

end CatLib.Haagerup
