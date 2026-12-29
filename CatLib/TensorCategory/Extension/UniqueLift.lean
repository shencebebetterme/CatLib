/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:10:26 +08:00
-/
module

public import CatLib.TensorCategory.Extension.LiftIsomorphism

/-! # Uniqueness of an action with prescribed braided equivalence classes

If the identity has no nontrivial tensor automorphism, the comparison of
two equivalences, when it exists, is unique. In particular the multiplication
square for an objectwise comparison of two lifted actions is automatic.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] {G : Type*} [Group G]
    {ρ : G →* BraidedAutEquivClass k C} [Subsingleton (TensorIdentityAut C)]

theorem Representatives.Comparisons.app_eq {R : Representatives ρ}
    (m n : R.Comparisons) (a b : G) (X : C) :
    (m.iso a b).hom.app X = (n.iso a b).hom.app X := by
  have h := TensorIdentityAut.difference_app (R.T (a*b)).equiv (m.iso a b) (n.iso a b) X
  rw [Subsingleton.elim (TensorIdentityAut.difference _ _ _) 1,
    TensorIdentityAut.one_app,Category.comp_id] at h
  exact h

/-- Uniqueness up to an isomorphism of actions, including the unit constraint. -/
theorem Lift.isomorphic_of_subsingleton (L M : Lift ρ) : L.Isomorphic M := by
  let u := L.representatives.change M.representatives
  refine ⟨u,?_⟩
  intro a b X
  rw [L.comparisons.app_eq (u.pull M.comparisons) a b X]
  exact u.square_pull M.comparisons a b X

end CatLib.BraidedAutEquivClass
