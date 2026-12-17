/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:08:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskActions
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Concatenation of three disks

Packaging a colored word and its comparison map together keeps track
of the change of length index from (n+m)+l to n+(m+l).
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I C : Type*} [Category* C] [MonoidalCategory C] (F : I → C)

structure Layout (X : C) where
  size : ℕ
  colors : Fin size → I
  map : X ⟶ word F colors

def Layout.extend {X : C} (L : Layout F X) (i : I) : Layout F (X ⊗ F i) :=
  ⟨L.size+1,append L.colors i,L.map ▷ F i⟩

variable {n m l : ℕ} (a : Fin n → I) (b : Fin m → I) (d : Fin l → I)
local notation "A" => word F a
local notation "B" => word F b
local notation "D" => word F d

def leftLayout : Layout F ((A ⊗ B) ⊗ D) :=
  ⟨_,concat (concat a b) d,(concatIso F a b).hom ▷ D ≫ (concatIso F (concat a b) d).hom⟩

def rightLayout : Layout F ((A ⊗ B) ⊗ D) :=
  ⟨_,concat a (concat b d),(α_ A B D).hom ≫ A ◁ (concatIso F b d).hom ≫
      (concatIso F a (concat b d)).hom⟩

def Layout.pre {X Y : C} (L : Layout F X) (f : Y ⟶ X) : Layout F Y :=
  ⟨L.size,L.colors,f ≫ L.map⟩

private theorem reassoc {X Y Z U V W : C} (p : Y ⊗ Z ⟶ U) (q : X ⊗ U ⟶ V) :
    (α_ X Y (Z ⊗ W)).hom ≫ X ◁ ((α_ Y Z W).inv ≫ p ▷ W) ≫
      (α_ X U W).inv ≫ q ▷ W =
    (α_ (X ⊗ Y) Z W).inv ≫ ((α_ X Y Z).hom ≫ X ◁ p ≫ q) ▷ W := by
  monoidal

private theorem left_succ (i : I) :
    leftLayout F a b (append d i) =
      ((leftLayout F a b d).extend F i).pre F (α_ (A ⊗ B) D (F i)).inv := by
  apply congrArg (Layout.mk (F := F) _ (append (concat (concat a b) d) i))
  change (concatIso F a b).hom ▷ (D ⊗ F i) ≫
    (α_ _ _ _).inv ≫ (concatIso F (concat a b) d).hom ▷ F i =
    (α_ _ _ _).inv ≫ ((concatIso F a b).hom ▷ D ≫ (concatIso F (concat a b) d).hom) ▷ F i
  rw [associator_inv_naturality_left_assoc,comp_whiskerRight]

private theorem right_succ (i : I) :
    rightLayout F a b (append d i) =
      ((rightLayout F a b d).extend F i).pre F (α_ (A ⊗ B) D (F i)).inv := by
  apply congrArg (Layout.mk (F := F) _ (append (concat a (concat b d)) i))
  exact reassoc (W := F i) (concatIso F b d).hom (concatIso F a (concat b d)).hom

theorem layouts : leftLayout F a b d = rightLayout F a b d := by
  induction l with
  | zero =>
    apply congrArg (Layout.mk (F := F) _ (concat a b))
    change (concatIso F a b).hom ▷ 𝟙_ C ≫ (ρ_ _).hom =
      (α_ A B (𝟙_ C)).hom ≫ A ◁ (ρ_ B).hom ≫ (concatIso F a b).hom
    monoidal
  | succ l ih =>
    have h : d = append (d ∘ Fin.succ) (d 0) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [h,left_succ,right_succ,ih]

end CatLib.Frobenius.Disk
