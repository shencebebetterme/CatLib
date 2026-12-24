/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:45:46 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Matrices

/-! # Diagonal scalar matrices in an additive envelope

In the monoidal case the tensor of diagonal matrices is again
diagonal, with entries given by pairwise products.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Category MonoidalCategory MonoidalLinear CStarCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    (A : Mat_ C)

def diag : (A.ι → ℂ) →ₗ[ℂ] (A ⟶ A) where
  toFun x i j := x j • (𝟙 A) i j
  map_add' x y := by
    funext i j
    exact add_smul (x j) (y j) ((𝟙 A) i j)
  map_smul' z x := by
    funext i j
    exact mul_smul z (x j) ((𝟙 A) i j)

theorem diag_entry (x : A.ι → ℂ) (i j : A.ι) : diag A x i j = x j • (𝟙 A) i j := rfl

theorem diag_self (x : A.ι → ℂ) (i : A.ι) : diag A x i i = x i • 𝟙 (A.X i) := by
  rw [diag_entry,Mat_.id_apply_self]

theorem comp_diag {B : Mat_ C} (f : B ⟶ A) (x : A.ι → ℂ) (i : B.ι) (j : A.ι) :
    (f ≫ diag A x) i j = x j • f i j := by
  simp only [Mat_.comp_apply,diag_entry,Linear.comp_smul,← Finset.smul_sum]
  rw [← Mat_.comp_apply,comp_id]

theorem diag_mul (x y : A.ι → ℂ) : diag A (x*y) = diag A y ≫ diag A x := by
  funext i j
  rw [comp_diag,diag_entry,diag_entry,Pi.mul_apply,mul_smul]

theorem diag_dagger [DaggerCategory C] [DaggerLinear C] (x : A.ι → ℂ) :
    diag A (star x) = dagger (diag A x) := by
  funext i j
  change star (x j) • (𝟙 A) i j = dagger (x i • (𝟙 A) j i)
  rw [DaggerLinear.smul]
  by_cases e : i = j
  · subst j
    rw [Mat_.id_apply_self,DaggerCategory.dagger_id]
  rw [Mat_.id_apply_of_ne _ _ _ e,Mat_.id_apply_of_ne _ _ _ (Ne.symm e),
    show dagger (0 : A.X j ⟶ A.X i) = 0 from map_zero (daggerMap _ _),smul_zero,smul_zero]

theorem diag_tensor [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (B : Mat_ C) (x : A.ι → ℂ) (y : B.ι → ℂ) :
    diag A x ⊗ₘ diag B y = diag (A ⊗ B) (fun z => x z.1 * y z.2) := by
  funext i j
  rw [diag_entry,← id_tensorHom_id]
  change (x j.1 • (𝟙 A) i.1 j.1) ⊗ₘ (y j.2 • (𝟙 B) i.2 j.2) =
    (x j.1 * y j.2) • ((𝟙 A) i.1 j.1 ⊗ₘ (𝟙 B) i.2 j.2)
  rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,smul_whiskerRight,
    whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,mul_smul]

end CatLib.AdditiveEnvelope
