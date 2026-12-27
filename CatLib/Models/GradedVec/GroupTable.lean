/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.Models.GradedVec.Categories

/-! # Realization of group tables by graded vector spaces -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

namespace CatLib

universe u
variable {n : ℕ} {G : Type u} [Group G] [DecidableEq G]

/-- The fusion rule of a group in a numbered basis. -/
def pointedTable (e : Fin n ≃ G) : FusionTable n :=
  FusionTable.reindex (FusionTable.ofMul G) e

/-- The simple objects of the graded category are the homogeneous lines. Tensoring
two such lines gives one copy of the line of product degree. -/
theorem gradedVec_categoryTable (K : Type u) [Field K] [IsAlgClosed K] (e : Fin n ≃ G) :
    categoryTable K (e.trans (GradedVec.simpleClassEquiv K)) = pointedTable e := by
  funext i j k
  let L (g : G) := GradedVec.line K g
  let φ (g : G) : ((GradedVec.simpleClassEquiv K) g).rep ≅ L g :=
    SimpleClass.repOfIso (L g)
  refine ((Linear.homCongr K (Iso.refl ((GradedVec.simpleClassEquiv K) (e k)).rep)
    ((φ (e i) ⊗ᵢ φ (e j)) ≪≫ GradedVec.lineTensorIso K (e i) (e j) ≪≫
      (φ (e i * e j)).symm)).finrank_eq).trans ?_
  classical
  rw [simpleClass_hom_finrank]
  simp [pointedTable, FusionTable.reindex, FusionTable.ofMul, eq_comm]

/-- Number the cyclic group of order `n` by its exponents. -/
def cyclicLabels (n : ℕ) : Fin n ≃ Multiplicative (Fin n) := Equiv.refl _

end CatLib
