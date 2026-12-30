/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:51:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.QuotientComparison
public import CatLib.FusionCategory.AugmentedProjection
public import CatLib.TensorCategory.Condensation.AugmentedCriterion
public import CatLib.TensorCategory.Exactness.TensorImages

/-! # Uniqueness of augmented descent on a rigid source

A monoidal transformation out of the image of the underlying objects
factors uniquely through descent when it has the given character at the
unit. Rigidity makes the factor an isomorphism of monoidal functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A : C} [MonObj A] [IsCommMonObj A]
    (tr : ∀ X : C, Centralizes X A) (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)

local notation "E" => augmentedEquivalence F tr ha dom χ dim
local notation "t" => RightModules.augmentedMonadAction F (Mon.mk A) χ

variable {W : Type*} [Category* W] [MonoidalCategory W]
    (R : W ⥤ LocalModules A) [R.Monoidal]

/-- The universal projection, reindexed by a monoidal functor. -/
def reindexedProjection : (R ⋙ forget A) ⋙ F ⟶ R ⋙ (E).equiv.functor :=
  (Functor.associator R (forget A) F).hom ≫
    Functor.whiskerLeft R (augmentedProjection F tr ha dom χ dim)

local notation "p" => reindexedProjection F tr ha dom χ dim R

instance reindexedProjection_monoidal : (p).IsMonoidal := by
  unfold reindexedProjection
  infer_instance

omit [MonoidalCategory W] [R.Monoidal] in
@[simp] theorem reindexedProjection_app (X : W) :
    (p).app X = (t).quotient (R.obj X).obj :=
  Category.id_comp _

instance reindexedProjection_epi (X : W) : Epi ((p).app X) := by
  rw [reindexedProjection_app]
  infer_instance

instance reindexedProjection_epi_tensor (X Y : W) : Epi ((p).app X ⊗ₘ (p).app Y) :=
  MultiringCategory.epi_tensorHom k _ _

variable (T : W ⥤ D) [T.Monoidal] (q : (R ⋙ forget A) ⋙ F ⟶ T) [q.IsMonoidal]
    (w : F.map ((forget A).map (ε R)) ≫ q.app (𝟙_ W) = χ.hom ≫ ε T)

include w in
theorem exists_augmented_factor (X : W) :
    ∃ f, (p).app X ≫ f = q.app X := by
  rw [reindexedProjection_app]
  exact ⟨coequalizer.desc (q.app X) (balance_of_unit A R F T q χ w X),coequalizer.π_desc ..⟩

variable [RightRigidCategory W]

/-- Recognition of a functor realizing a specified character. No exactness
or dominance of the candidate `T` is needed. -/
def augmentedComparison : R ⋙ (E).equiv.functor ≅ T :=
  MonoidalQuotient.comparison (p) q (exists_augmented_factor F tr ha dom χ dim R T q w)

instance augmentedComparison_monoidal :
    (augmentedComparison F tr ha dom χ dim R T q w).hom.IsMonoidal :=
  MonoidalQuotient.comparison_monoidal (p) q (exists_augmented_factor F tr ha dom χ dim R T q w)

@[reassoc] theorem augmentedComparison_hom_app (X : W) :
    (augmentedProjection F tr ha dom χ dim).app (R.obj X) ≫
      (augmentedComparison F tr ha dom χ dim R T q w).hom.app X = q.app X := by
  have e := MonoidalQuotient.comparison_hom_app (p) q
    (exists_augmented_factor F tr ha dom χ dim R T q w) X
  rw [reindexedProjection_app] at e
  exact e

/-- Compatibility with the universal projection determines the comparison. -/
theorem eq_augmentedComparison (j : R ⋙ (E).equiv.functor ≅ T)
    (e : ∀ X, (augmentedProjection F tr ha dom χ dim).app (R.obj X) ≫
      j.hom.app X = q.app X) :
    j = augmentedComparison F tr ha dom χ dim R T q w := by
  ext X
  apply (cancel_epi ((augmentedProjection F tr ha dom χ dim).app (R.obj X))).mp
  rw [e,augmentedComparison_hom_app]

end CatLib.LocalModules
