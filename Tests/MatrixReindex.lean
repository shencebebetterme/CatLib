/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:18:10 +08:00
-/
module

import CatLib.CategoryTheory.Linear.MatrixFunctor
import CatLib.CategoryTheory.Linear.MatrixSymmetry
import CatLib.CategoryTheory.Linear.MatrixWhiskering

/-! # Index maps and tensor functors on the additive envelope -/

namespace Tests.MatrixReindex
open CategoryTheory MonoidalCategory CatLib.AdditiveEnvelope

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

/-- All source indices may be sent to the same column. -/
example {M : Mat_ C} {X Y : C} (f : ∀ i, M.X i ⟶ X) (g : X ⟶ Y) (i : M.ι) :
    (reindexMap (M := M) (N := (Mat_.embedding C).obj X) (fun _ => PUnit.unit) f ≫
      (Mat_.embedding C).map g) i PUnit.unit = f i ≫ g :=
  reindexMap_comp_apply _ _ _ _ _

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C]
    [MonoidalPreadditive D] [BraidedCategory C] [BraidedCategory D]

noncomputable example (F : C ⥤ D) [F.Additive] [F.Braided] : F.mapMat_.Braided :=
  inferInstance

example (F : C ⥤ D) [F.Additive] [F.Monoidal] (M N : Mat_ C) (i : M.ι) (j : N.ι) :
    Functor.LaxMonoidal.μ F.mapMat_ M N (i,j) (i,j) =
      Functor.LaxMonoidal.μ F (M.X i) (N.X j) := by
  change (mapTensorIso F M N).hom (i,j) (i,j) = _
  rw [mapTensorIso_hom]
  exact reindexMap_apply (M := F.mapMat_.obj M ⊗ F.mapMat_.obj N)
    (N := F.mapMat_.obj (M ⊗ N)) (Equiv.refl _) _ (i,j)

#print axioms CatLib.AdditiveEnvelope.reindexMap_comp
#print axioms CatLib.AdditiveEnvelope.comp_reindexMap_apply_of_injective
#print axioms CatLib.AdditiveEnvelope.reindexIsoOfInverse
#print axioms CatLib.AdditiveEnvelope.kronecker_reindex
#print axioms CatLib.AdditiveEnvelope.map_reindex
#print axioms CatLib.AdditiveEnvelope.map_tensor_natural

end Tests.MatrixReindex
