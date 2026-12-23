/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:45:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Pull
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Insert

/-! # The R-matrix of the double after passing to right modules -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Augmented.Central
variable {A : Augmented C} [BraidedCategory C] (c : A.Central)
variable [RigidCategory C] [RigidCategory A.T.Algebra] (P : HopfDouble.Relative A.T.forget)
open scoped HopfDouble.Centralizer
local notation "D" => HopfDouble.Relative.double P

local notation "K" => Comparison.restrict (comparison c P)
local notation "J" => Functor.asIsomorphism (K)
local notation "R" => IsoCat.toEquivalence (J)

theorem matrix_transfer (X Y : C) :
    (c.matrix P).R.app X Y = P.matrix.R.app X Y ≫
      ((c.comparison P).i.hom.app Y ⊗ₘ (c.comparison P).i.hom.app X) := by
  let e := c.comparison P
  let b := e.pullBraiding P.matrix
  let bD := P.matrix.braiding
  let : BraidedCategory (c.realization P).T.Algebra := b
  let : P.comparison.Braided := by
    refine { comparisonMonoidal P.doubleAdjunction with braided := ?_ }
    intro U V
    have h : P.matrix.braiding = comparisonBraiding P.doubleAdjunction :=
      comparison_braiding P.doubleAdjunction
    unfold bD
    rw [h]
    let := comparisonBraiding P.doubleAdjunction
    let : P.comparison.asEquivalence.functor.Monoidal := comparisonMonoidal P.doubleAdjunction
    let : P.comparison.Braided := forward_braided P.comparison.asEquivalence
    exact Functor.LaxBraided.braided (F := P.comparison) U V
  let : (R).functor.Braided := e.pull_braided P.matrix
  let := inverseBraided (R)
  let : (c.iso P).toEquivalence.functor.Braided :=
    inferInstanceAs (P.comparison ⋙ (R).inverse).Braided
  have h : transported (c.iso P).toEquivalence = b := transported_eq _
  unfold matrix
  erw [h]
  exact e.pull_matrix P.matrix X Y

end Augmented.Central
end CatLib.Bimonad
