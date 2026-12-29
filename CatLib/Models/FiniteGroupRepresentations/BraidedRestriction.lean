/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:21:15 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Restriction
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided restriction along a homomorphism of groups

Precomposition preserves the ordinary symmetry because the tensorator
is the identity on the underlying vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {G L : Type u} [Group G] [Group L]

@[instance_reducible] def precomposeBraided (f : L →* G) :
    (show FDRep k G ⥤ FDRep k L from Action.res _ f).Braided where
  toMonoidal := precomposeMonoidal k f
  braided X Y := by
    apply Action.hom_ext
    change 𝟙 _ ≫ (β_ X.V Y.V).hom = (β_ X.V Y.V).hom ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]

/-- Transport of finite-dimensional representations along a group
isomorphism as a linear braided equivalence. -/
def braidedRestriction (f : L ≃* G) : LinearBraidedEquivalence k (FDRep k G) (FDRep k L) where
  equiv := Action.resEquiv _ f
  additive := ⟨by intros; rfl⟩
  linear := ⟨by intros; rfl⟩
  braided := precomposeBraided k f.toMonoidHom

end CatLib.FiniteGroupRepresentations
