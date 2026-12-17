/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:35:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockInduction
public import CatLib.FusionCategory.Frobenius.DiskMap
public import CatLib.CategoryTheory.Monoidal.BraidedProduct

/-! # Colored braids under an exterior tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open scoped CategoryTheory.Prod
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I C D E : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [Category* E] [MonoidalCategory E] [BraidedCategory E]
    (T : C × D ⥤ E) [T.Braided] (F : I → C) (G : I → D) (Q : I → E)
    (a : ∀ i, Q i ≅ T.obj (F i,G i))

def diskIso : {n : ℕ} → (w : Fin n → I) →
    word Q w ≅ T.obj (word F w,word G w)
  | 0, _ => Functor.Monoidal.εIso T
  | _+1, w => combine (diskIso (w ∘ Fin.succ)) (a (w 0))

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]
    [HasBiproduct F] [HasBiproduct G] [HasBiproduct Q] {n : ℕ} {w z : Fin n → I}

theorem disk_square (b : GroupOn n) (h : z ∘ endpointPerm n b = w) :
    Square (diskIso T F G Q a w) (diskIso T F G Q a z)
      (block F w z b ×ₘ block G w z b) (block Q w z b) := by
  refine block_induction (fun w z b => Square (diskIso T F G Q a w) (diskIso T F G Q a z)
    (block F w z b ×ₘ block G w z b) (block Q w z b)) ?_ ?_ ?_ ?_ ?_ b h
  · intro m t
    simp only [block,move,map_one,Aut.one_asIso,Iso.refl_hom,Category.id_comp,incl_proj]
    exact identity _
  · intro m t i j
    rw [block_zero,block_zero,block_zero]
    let e := diskIso T F G Q a t
    have mid := (identity e).tensor (swap (a i) (a j))
    rw [id_tensorHom,id_tensorHom] at mid
    exact (associate e (a i) (a j)).comp (mid.comp
      ((associate e (a j) (a i)).symm (Iso.hom_inv_id _) (Iso.inv_hom_id _)))
  · intro m t s i k ih
    rw [block_succ,block_succ,block_succ]
    have ht := ih.tensor (identity (a i))
    rw [tensorHom_id,tensorHom_id] at ht
    exact ht
  · intro m t y s c d hd _ ih jh
    rw [block_mul F t y s c d hd,block_mul G t y s c d hd,block_mul Q t y s c d hd]
    exact ih.comp jh
  · intro m t s d hd ih
    apply ih.symm
    · exact Prod.ext (block_inverse F hd) (block_inverse G hd)
    · rw [← block_mul Q s t s d d⁻¹ (matching_inverse hd),mul_inv_cancel]
      simp [block,move]

end CatLib.Frobenius.DiskMap
