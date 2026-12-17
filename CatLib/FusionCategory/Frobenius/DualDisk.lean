/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:31:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DualBlock
public import CatLib.FusionCategory.Frobenius.BlockInduction
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # The second disk action in equation (4.1) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DualBlock
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter BraidedFusionTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
variable {A B X Y U V A' B' X' Y' U' V' : C}

open Limits ArtinBraid ColoredBraid

variable {I : Type*} (F : I → C)

def labels (i : I) := ((F i)ᘁ : C)

def comparison : {n : ℕ} → (w : Fin n → I) →
    ((word F w)ᘁ : C) ≅ word (labels F) w
  | 0, _ => unitRightDual
  | _+1, w => combine (comparison (w ∘ Fin.succ)) (Iso.refl (labels F (w 0)))

variable [HasZeroMorphisms C] [HasBiproduct F] [HasBiproduct (labels F)]
  {n : ℕ} {w z : Fin n → I}

abbrev second (w z : Fin n → I) (b : GroupOn n) :=
  @block C _ _ I (labels F) _ _ (reverseBraiding C) n w z b

omit [HasBiproduct F] in
theorem second_zero (w : Fin n → I) (a b : I) :
    second F (append (append w a) b) (append (append w b) a)
      (generator (n+2) ⟨0,by omega⟩) =
    (α_ (word (labels F) w) (labels F a) (labels F b)).hom ≫
      word (labels F) w ◁ (β_ (labels F b) (labels F a)).inv ≫
      (α_ (word (labels F) w) (labels F b) (labels F a)).inv := by
  let := reverseBraiding C
  exact block_zero (labels F) w a b

theorem compatible (b : GroupOn n) (h : z ∘ endpointPerm n b = w) :
    Compatible (comparison F w) (comparison F z) (block F w z b) (second F w z b) := by
  refine block_induction (fun w z b => Compatible (comparison F w) (comparison F z)
    (block F w z b) (second F w z b)) ?_ ?_ ?_ ?_ ?_ b h
  · intro m t
    simp only [second,block,move,map_one,Aut.one_asIso,Iso.refl_hom,Category.id_comp,incl_proj]
    exact identity _
  · intro m t a b
    rw [block_zero,second_zero]
    let e := comparison F t
    let p := Iso.refl ((F a)ᘁ : C)
    let q := Iso.refl ((F b)ᘁ : C)
    have mid := (identity e).tensor (swap p q)
    rw [id_tensorHom,id_tensorHom] at mid
    exact (associate e p q).comp (mid.comp
      ((associate e q p).symm (Iso.hom_inv_id _) (Iso.hom_inv_id _)))
  · intro m t s a i ih
    rw [block_succ]
    have hr : second F (append t a) (append s a) (generator (m+1) ⟨i.val+1,by omega⟩) =
        second F t s (generator m i) ▷ labels F a := by
      let := reverseBraiding C
      exact block_succ (labels F) t s a i
    rw [hr]
    have ht := ih.tensor (identity (Iso.refl ((F a)ᘁ : C)))
    rw [tensorHom_id,tensorHom_id] at ht
    exact ht
  · intro m t y s a d hd _ ih jh
    have hr : second F t s (a*d) = second F t y d ≫ second F y s a := by
      let := reverseBraiding C
      exact block_mul (labels F) t y s a d hd
    rw [block_mul F t y s a d hd,hr]
    exact ih.comp jh
  · intro m t s d hd ih
    apply ih.symm _ (block_inverse F hd)
    let := reverseBraiding C
    exact block_inverse (labels F) hd

end CatLib.Frobenius.DualBlock
