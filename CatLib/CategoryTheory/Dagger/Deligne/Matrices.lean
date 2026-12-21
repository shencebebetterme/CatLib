/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:23:58 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Pairs
public import CatLib.CategoryTheory.Linear.MatrixTensor

/-! # The conjugate transpose on the additive envelope -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AdditiveEnvelope
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerLinear C]

instance matrixDagger : DaggerCategory (Mat_ C) where
  dagger f i j := dagger (f j i)
  dagger_id M := by
    funext i j
    by_cases h : i = j
    · subst j
      simp
    · rw [Mat_.id_apply_of_ne _ _ _ h,Mat_.id_apply_of_ne _ _ _ (Ne.symm h)]
      exact map_zero (daggerMap _ _)
  dagger_comp {M N P} f g := by
    funext i j
    rw [Mat_.comp_apply,Mat_.comp_apply]
    change daggerMap _ _ (∑ k, f j k ≫ g k i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => DaggerCategory.dagger_comp _ _)
  dagger_dagger f := by funext i j; exact DaggerCategory.dagger_dagger _

instance matrixLinear : DaggerLinear (Mat_ C) where
  add f g := by funext i j; exact DaggerLinear.add (f j i) (g j i)
  smul z f := by funext i j; exact DaggerLinear.smul z (f j i)

theorem dagger_apply {M N : Mat_ C} (f : M ⟶ N) (i : N.ι) (j : M.ι) :
    dagger f i j = dagger (f j i) := rfl

theorem unitaryReindex {M N : Mat_ C} (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ≅ N.X (e i))
    (h : ∀ i, IsUnitaryIso (f i)) : IsUnitaryIso (reindexIso e f) := by
  apply (cancel_epi (reindexIso e f).hom).mp
  rw [Iso.hom_inv_id]
  change reindexMap e _ ≫ dagger (reindexMap e _) = 𝟙 _
  funext i j
  rw [reindexMap_comp_apply,dagger_apply]
  by_cases u : i = j
  · subst j
    rw [reindexMap_apply,h,Iso.hom_inv_id,Mat_.id_apply_self]
  rw [reindexMap_ne _ _ (fun t => u (e.injective t).symm),Mat_.id_apply_of_ne _ _ _ u,
    show dagger (0 : M.X j ⟶ N.X (e i)) = 0 from map_zero (daggerMap _ _),Limits.comp_zero]

variable [MonoidalCategory C] [MonoidalPreadditive C] [UnitaryMonoidalCategory C]

instance matrixUnitary : UnitaryMonoidalCategory (Mat_ C) where
  tensor_dagger f g := by
    funext i j
    exact UnitaryMonoidalCategory.tensor_dagger (f j.1 i.1) (g j.2 i.2)
  associator_unitary M N P :=
    unitaryReindex (M := tensorFamily (tensorFamily M N) P) (N := tensorFamily M (tensorFamily N P))
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun i => α_ (M.X i.1.1) (N.X i.1.2) (P.X i.2))
        (fun _ => UnitaryMonoidalCategory.associator_unitary _ _ _)
  leftUnitor_unitary M :=
    unitaryReindex (M := tensorFamily unitFamily M) (N := M) (Equiv.punitProd M.ι)
      (fun i => λ_ (M.X i.2)) (fun _ => UnitaryMonoidalCategory.leftUnitor_unitary _)
  rightUnitor_unitary M :=
    unitaryReindex (M := tensorFamily M unitFamily) (N := M) (Equiv.prodPUnit M.ι)
      (fun i => ρ_ (M.X i.1)) (fun _ => UnitaryMonoidalCategory.rightUnitor_unitary _)

end AdditiveEnvelope
end CatLib
