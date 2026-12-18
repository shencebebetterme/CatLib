/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:41:27 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Intertwiner

/-! # Transport on tensor powers before and after diagonal pairing -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid Functor.LaxMonoidal Functor.Monoidal
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]

def word (F : A ⥤ D) [F.Monoidal] (X : A) :
    ∀ n, tensorPower (F.obj X) n ≅ F.obj (tensorPower X n)
  | 0 => εIso F
  | n+1 => whiskerRightIso (word F X n) (F.obj X) ≪≫ μIso F _ X

def tensorMap {U V : D} (u : U ⟶ V) : ∀ n, tensorPower U n ⟶ tensorPower V n
  | 0 => 𝟙 _
  | n+1 => tensorMap u n ⊗ₘ u

theorem repeat_comp {U V : D} (v : V ⟶ U) (u : U ⟶ V) (n : ℕ) :
    repeatMap (v ≫ u) n = tensorMap v n ≫ tensorMap u n := by
  induction n with
  | zero => simp [repeatMap,tensorMap]
  | succ n ih => rw [repeatMap,tensorMap,tensorMap,tensorHom_comp_tensorHom,ih]

variable {F : A ⥤ D} [F.Monoidal] {G : B ⥤ D} [G.Monoidal] {X : A} {Y : B}

theorem word_pair (u : F.obj X ⟶ G.obj Y) (n : ℕ) :
    (word F X n).hom ≫ pairedPower u n = tensorMap u n ≫ (word G Y n).hom := by
  induction n with
  | zero =>
    change ε F ≫ Functor.OplaxMonoidal.η F ≫ ε G = 𝟙 _ ≫ ε G
    rw [← Category.assoc,ε_η]
  | succ n ih =>
    let a := (word F X n).hom
    let b := (word G Y n).hom
    change (a ▷ _ ≫ μ F _ _) ≫ pairMap (pairedPower u n) u =
      (tensorMap u n ⊗ₘ u) ≫ b ▷ _ ≫ μ G _ _
    have h : a ≫ pairedPower u n = tensorMap u n ≫ b := ih
    rw [pairMap,Category.assoc,μ_δ_assoc,← tensorHom_id,← tensorHom_id,
      ← Category.assoc,tensorHom_comp_tensorHom,h,Category.id_comp,
      ← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id]

theorem word_diagonal (P : B ⥤ C) [P.Monoidal] (T : C × C ⥤ D) [T.Monoidal] (Y : B) (n : ℕ) :
    (word (P ⋙ Functor.diag C ⋙ T) Y n).hom =
      (powerIso T (P.obj Y) n).hom ≫ T.map ((word P Y n).hom ×ₘ (word P Y n).hom) := by
  induction n with
  | zero =>
    simp only [word,powerIso,εIso_hom,comp_ε,Functor.diag_ε,Functor.comp_map,T.map_id,Category.comp_id]
    rfl
  | succ n ih =>
    simp only [word, powerIso, Iso.trans_hom, whiskerRightIso_hom, μIso_hom,ih]
    simp only [comp_μ,Functor.diag_μ,Functor.comp_obj,Functor.comp_map,
      Functor.diag_obj,Functor.diag_map,T.map_id,Category.comp_id,comp_whiskerRight,Category.assoc]
    rw [μ_natural_left_assoc,← T.map_comp]
    rfl

end CatLib.DiagonalBraid
