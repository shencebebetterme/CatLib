/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:14:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordMotion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reassociating concatenated words without moving the strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type*} [Fintype I] (F : I → C) {n m l : ℕ}


theorem Motion.extend {u : Fin n → I} {v : Fin m → I} {f : word F u ⟶ word F v}
    (h : Motion F u v (fun _ => 1) f) (d : Fin l → I) :
    ∃ g, Motion F (concat u d) (concat v d) (fun _ => 1) g ∧
      (concatIso F u d).hom ≫ g = f ▷ word F d ≫ (concatIso F v d).hom := by
  cases h with
  | mk he =>
    simp only [map_one,Equiv.Perm.coe_one,Function.comp_id] at he
    subst u
    refine ⟨_,Motion.id F _ _ rfl,?_⟩
    simp [block,move]

omit [BraidedCategory C] in
private theorem assoc_more {X Y Z U A B P Q : C}
    (i : Y ⊗ Z ⟶ U) (j : X ⊗ U ⟶ A) (k : X ⊗ Y ⟶ P) (l : P ⊗ Z ⟶ B)
    (g : A ⟶ B) (h : X ◁ i ≫ j ≫ g = (α_ X Y Z).inv ≫ k ▷ Z ≫ l) :
    X ◁ ((α_ Y Z Q).inv ≫ i ▷ Q) ≫ ((α_ X U Q).inv ≫ j ▷ Q) ≫ g ▷ Q =
      (α_ X Y (Z ⊗ Q)).inv ≫ k ▷ (Z ⊗ Q) ≫ (α_ P Z Q).inv ≫ l ▷ Q := by
  rw [whiskerLeft_comp,Category.assoc,Category.assoc,← comp_whiskerRight,
    associator_inv_naturality_middle_assoc,← comp_whiskerRight,h]
  monoidal

theorem associate_action (e : Fin n → I) (a : Fin m → I) (b : Fin l → I) :
    ∃ f, Motion F (concat e (concat a b)) (concat (concat e a) b) (fun _ => 1) f ∧
      word F e ◁ (concatIso F a b).hom ≫ (concatIso F e (concat a b)).hom ≫ f =
      (α_ (word F e) (word F a) (word F b)).inv ≫ (concatIso F e a).hom ▷ word F b ≫
        (concatIso F (concat e a) b).hom := by
  induction l with
  | zero =>
    refine ⟨_,Motion.id F (concat e a) _ rfl,?_⟩
    change word F e ◁ (ρ_ (word F a)).hom ≫ (concatIso F e a).hom ≫ 𝟙 _ =
      (α_ (word F e) (word F a) (𝟙_ C)).inv ≫ (concatIso F e a).hom ▷ (𝟙_ C) ≫
        (ρ_ (word F (concat e a))).hom
    monoidal
  | succ l ih =>
    let d := b ∘ Fin.succ
    obtain ⟨f,hf,eq⟩ := ih d
    refine ⟨_,hf.pad (b 0) (fun _ => 1) (map_one (addStrand _)).symm,?_⟩
    exact assoc_more (Q := F (b 0)) _ _ _ _ _ eq

end CatLib.Frobenius.Disk
