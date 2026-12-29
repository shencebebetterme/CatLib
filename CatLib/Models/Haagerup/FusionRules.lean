/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:28:15 +08:00
-/
module

public import CatLib.Models.Haagerup.Realization
public import CatLib.Models.RankFour.Membership
public import CatLib.Classification.RankFour.NormalForm
public import CatLib.FusionRing.Table.CodegreeMatrix
public import Mathlib.NumberTheory.Real.Irrational

/-! # The fusion rules of the rank-four Haagerup category

The four positive dimensions determine duality. In a symmetric
multiplication tensor, separating the two coefficients in ℚ(√13)
determines the ten unknown triple multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory RankFour RankFour.Model
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem counts {a b c x y z : ℕ}
    (eq : (a:ℝ) * ((1+Real.sqrt 13)/2) + b * ((3+Real.sqrt 13)/2) + c * ((5+Real.sqrt 13)/2) =
      x * ((1+Real.sqrt 13)/2) + y * ((3+Real.sqrt 13)/2) + z * ((5+Real.sqrt 13)/2)) :
    a + b + c = x + y + z ∧ b + 2*c = y + 2*z := by
  have irr : Irrational (Real.sqrt 13) := by decide +kernel
  have e : (a+b+c : ℤ) - (x+y+z) = 0 := by
    by_contra h
    apply (irr.intCast_mul h).ne_int ((x+3*y+5*z:ℤ) - (a+3*b+5*c))
    push_cast
    linarith only [eq]
  have w : (b:ℝ) + 2*c = y + 2*z := by
    have le : (a:ℝ)+b+c = x+y+z := by exact_mod_cast sub_eq_zero.mp e
    linarith only [eq,le,congrArg (· * Real.sqrt 13) le]
  exact ⟨by omega,by exact_mod_cast w⟩

/-- The H₁ dimensions determine the entire table in a unit-first numbering. -/
theorem table_unique (t : FusionTable 4) (laws : t.Laws 0 id)
    (ch : t.DimensionCharacter haagerupDims) : t = haagerupH1.table := by
  have e (i j : Fin 4) :
      t i j 1 + t i j 2 + t i j 3 =
        haagerupH1.table i j 1 + haagerupH1.table i j 2 + haagerupH1.table i j 3 ∧
      t i j 2 + 2 * t i j 3 = haagerupH1.table i j 2 + 2 * haagerupH1.table i j 3 := by
    apply counts
    have eq := (ch.map_mul i j).symm.trans (haagerup_character.map_mul i j)
    simp only [Fin.sum_univ_four,laws.coeff_unit,haagerupH1.table_laws.coeff_unit,
      Model.dual,id_eq,haagerupDims,Matrix.cons_val] at eq
    linarith only [eq]
  have h11 := e 1 1
  have h12 := e 1 2
  have h13 := e 1 3
  have h22 := e 2 2
  have h23 := e 2 3
  have h33 := e 3 3
  rw [selfDual_normal_form t laws] at h11 h12 h13 h22 h23 h33 ⊢
  simp only [Model.table,selfDualPresentation,selfDualTable,Matrix.cons_val] at h11 h12 h13 h22 h23 h33
  rw [selfDualPresentation, Model.table]
  congr 1 <;> omega

/-- Recognition depends only on the positive dimension vector. -/
theorem category_table {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 4 ≃ SimpleClass C) (de : ∀ i, fusionFPDim ℂ (e i).rep = haagerupDims i) :
    categoryTable ℂ e = haagerupH1.table := by
  let := Fintype.ofEquiv (Fin 4) e
  have h := categoryTable_laws ℂ e
  have d (i) : (categoryTable ℂ e).fpDim i = haagerupDims i :=
    (categoryTable_fpDim ℂ e i).trans (de i)
  have u : e.symm (fusionUnitClass ℂ) = 0 := by
    apply dimensions_injective
    rw [← de,Equiv.apply_symm_apply,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
    rfl
  have dual : (fun i => e.symm (fusionDualClass ℂ (e i))) = id := by
    funext i
    apply dimensions_injective
    rw [← d,← d]
    exact h.fpDim_dual i
  rw [u,dual] at h
  exact table_unique _ h ((funext d) ▸ h.fpDim_dimensionCharacter)

/-- All four labels are self-dual, with fusion multiplicities given by
the H₁ row of the rank-four catalog. -/
theorem h1_table : ∃ e : Fin 4 ≃ SimpleClass H1, categoryTable ℂ e = haagerupH1.table := by
  obtain ⟨e,de⟩ := h1_numbering
  exact ⟨e,category_table e de⟩

/-- A categorification of the H₁ row by the dual side of the Haagerup subfactor. -/
def h1Realization : FusionTable.Realization.{1,0} ℂ haagerupH1.table_laws :=
  FusionTable.Realization.ofTable ℂ _ H1 h1_table.choose h1_table.choose_spec

local instance : RigidCategory H1 := h1Fusion.rigid
local instance : MonoidalPreadditive H1 := h1Fusion.monoidalPreadditive

theorem h1_represents : haagerupH1.Represents H1 := ⟨h1Realization.identification⟩

/-- Morita equivalence identifies the braided center of this model with
that of the original six-object Haagerup category. -/
def h1CenterEquivalence :
    LinearBraidedEquivalence ℂ (Center H1) (Center Category) := by
  let : Nonempty (SimpleClass (RightModules algebra.X)) :=
    ⟨SimpleClass.of (RightModules.regular algebra.X)⟩
  exact bimoduleCenterEquivalence ℂ algebra separable indecomposable

end CatLib.Haagerup
