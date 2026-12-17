/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:25:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixBraiding

/-! # Symmetry on the additive envelope -/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [SymmetricCategory C]

instance : SymmetricCategory (Mat_ C) where
  symmetry M N := by
    change reindexMap (M := tensorFamily M N) (N := tensorFamily N M)
      (Equiv.prodComm M.ι N.ι) (fun i => (β_ (M.X i.1) (N.X i.2)).hom) ≫
      reindexMap (M := tensorFamily N M) (N := tensorFamily M N)
      (Equiv.prodComm N.ι M.ι) (fun i => (β_ (N.X i.1) (M.X i.2)).hom) = 𝟙 (tensorFamily M N)
    rw [reindexMap_comp, id_eq_reindex]
    refine reindexMap_congr (fun i => rfl) (fun i => ?_)
    rcases i with ⟨i,j⟩
    change ((β_ (M.X i) (N.X j)).hom ≫ (β_ (N.X j) (M.X i)).hom) ≫ 𝟙 _ = 𝟙 _
    rw [SymmetricCategory.symmetry, Category.comp_id]

end CatLib.AdditiveEnvelope
