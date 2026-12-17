/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:13:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordMotion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # A positive block interchange acts by the braiding -/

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

open BraidedCategory
private theorem pass_more {B A X Y U V : C} (i : B ⊗ A ⟶ U)
    (j : (B ⊗ X) ⊗ A ⟶ V) (f : U ⊗ X ⟶ V)
    (h : i ▷ X ≫ f = (α_ B A X).hom ≫ B ◁ (β_ A X).hom ≫ (α_ B X A).inv ≫ j) :
    ((α_ B A Y).inv ≫ i ▷ Y) ▷ X ≫
      ((α_ U Y X).hom ≫ U ◁ (β_ Y X).hom ≫ (α_ U X Y).inv) ≫ f ▷ Y =
      (α_ B (A ⊗ Y) X).hom ≫ B ◁ (β_ (A ⊗ Y) X).hom ≫
        (α_ B X (A ⊗ Y)).inv ≫ (α_ (B ⊗ X) A Y).inv ≫ j ▷ Y := by
  simp only [comp_whiskerRight,Category.assoc]
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,← comp_whiskerRight,h,braiding_tensor_left_hom]
  monoidal

theorem pass_action (b : Fin m → I) (a : Fin n → I) (x : I) :
    ∃ f, Motion F (append (concat b a) x) (concat (append b x) a)
      (fun N => pass (strand N) 0 n) f ∧
    (concatIso F b a).hom ▷ F x ≫ f =
      (α_ (word F b) (word F a) (F x)).hom ≫ word F b ◁ (β_ (word F a) (F x)).hom ≫
        (α_ (word F b) (F x) (word F a)).inv ≫ (concatIso F (append b x) a).hom := by
  induction n with
  | zero =>
    refine ⟨_,Motion.id F (append b x) _ rfl,?_⟩
    change (ρ_ (word F b)).hom ▷ F x ≫ 𝟙 _ =
      (α_ (word F b) (𝟙_ C) (F x)).hom ≫ word F b ◁ (β_ (𝟙_ C) (F x)).hom ≫
        (α_ (word F b) (F x) (𝟙_ C)).inv ≫ (ρ_ (word F b ⊗ F x)).hom
    rw [braiding_tensorUnit_left]
    monoidal
  | succ n ih =>
    let d := a ∘ Fin.succ
    obtain ⟨f,hf,eq⟩ := ih d
    have hp := hf.pad (a 0) (fun N => pass (strand N) 1 n) (add_pass 0 n (by omega)).symm
    have hs := Motion.swap F (concat b d) (a 0) x
    refine ⟨_,hs.comp hp _ rfl,?_⟩
    exact pass_more (Y := F (a 0)) _ _ f eq

theorem cross_action (a : Fin n → I) (b : Fin m → I) :
    ∃ f, Motion F (concat a b) (concat b a) (fun N => cross (strand N) 0 n m) f ∧
    (concatIso F a b).hom ≫ f =
      (β_ (word F a) (word F b)).hom ≫ (concatIso F b a).hom := by
  induction m with
  | zero =>
    suffices ∀ {k : ℕ} (u : Fin k → I), ∃ f, Motion F u (concat b u) (fun _ => 1) f ∧
        f = (λ_ (word F u)).inv ≫ (concatIso F b u).hom by
      obtain ⟨f,hf,eq⟩ := this a
      refine ⟨f,hf,?_⟩
      change (ρ_ (word F a)).hom ≫ f = (β_ (word F a) (𝟙_ C)).hom ≫ _
      rw [eq,braiding_tensorUnit_right,Category.assoc]
    intro k u
    induction k with
    | zero =>
      have e : u = b := Subsingleton.elim _ _
      subst u
      refine ⟨_,Motion.id F b _ rfl,?_⟩
      change 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom
      monoidal
    | succ k ih =>
      obtain ⟨u',x,rfl⟩ : ∃ (d : Fin k → I) (x : I), u = append d x :=
        ⟨u ∘ Fin.succ,u 0,by funext i; cases i using Fin.cases <;> rfl⟩
      let u := append u' x
      let d := u ∘ Fin.succ
      obtain ⟨f,hf,eq⟩ := ih d
      refine ⟨_,hf.pad (u 0) (fun _ => 1) (map_one (addStrand k)).symm,?_⟩
      change f ▷ F (u 0) = (λ_ (word F d ⊗ F (u 0))).inv ≫
        (α_ (𝟙_ C) (word F d) (F (u 0))).inv ≫ (concatIso F b d).hom ▷ F (u 0)
      rw [eq,comp_whiskerRight]
      monoidal
  | succ m ih =>
    obtain ⟨b',x,rfl⟩ : ∃ (d : Fin m → I) (x : I), b = append d x :=
      ⟨b ∘ Fin.succ,b 0,by funext i; cases i using Fin.cases <;> rfl⟩
    let b := append b' x
    let d := b ∘ Fin.succ
    obtain ⟨f,hf,eq⟩ := ih d
    have hp := hf.pad (b 0) (fun N => cross (strand N) 1 n m) (add_cross 0 n m (by omega)).symm
    obtain ⟨g,hg,eg⟩ := pass_action F d a (b 0)
    refine ⟨_,hp.comp hg (fun N => cross (strand N) 0 n (m+1)) rfl,?_⟩
    change ((α_ (word F a) (word F d) (F (b 0))).inv ≫ (concatIso F a d).hom ▷ F (b 0)) ≫
      f ▷ F (b 0) ≫ g = (β_ (word F a) (word F d ⊗ F (b 0))).hom ≫ _
    rw [Category.assoc,← comp_whiskerRight_assoc,eq,comp_whiskerRight,Category.assoc,eg,
      braiding_tensor_right_hom]
    simp only [Category.assoc]
    rfl

end CatLib.Frobenius.Disk
