/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:24:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MotionLinks

/-! # A face of a chamber together with its two endpoint loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l : ℕ}


open Spelling

variable {a b d e : Index I} (u : Spelling a) (v : Spelling b) (x : Spelling d)
    (y : Spelling e)

def Panel (W : Fin n → I) {U : C} (φ : U ≅ word F W)
    (s : U ⟶ Spelling.four F u v x y) (i j k l : ℕ) : Prop :=
  ∃ f, Links F W (joined u.seq v.seq x.seq y.seq) (chord i j) (chord k l)
      (middlePair b.1 d.1 e.1) (firstPair a.1 b.1 d.1 e.1) f ∧
    φ.hom ≫ f = s ≫ (fourIso u.seq v.seq x.seq y.seq F).hom

theorem Panel.align_to {W : Fin n → I} {U : C} {φ : U ≅ word F W}
    {s : U ⟶ Spelling.four F u v x y} {i j k l : ℕ}
    (h : Panel F u v x y W φ s i j k l)
    (u' : Spelling a) (v' : Spelling b) (x' : Spelling d) (y' : Spelling e) :
    Panel F u' v' x' y' W φ (s ≫ (align F u u' v v' x x' y y').hom) i j k l := by
  obtain ⟨f,hf,eq⟩ := h
  obtain ⟨g,hg,c₀,c₁,eg⟩ := align_action F u u' v v' x x' y y'
  rw [zero_interval] at c₀
  rw [one_interval] at c₁
  refine ⟨_,hf.after g hg c₀ c₁,?_⟩
  rw [← Category.assoc,eq,Category.assoc,eg,Category.assoc]

theorem chord_eq (i j k : ℕ) (hi : i < j) (hj : j ≤ n) (he : i+k=j) :
    chord i j n = twist (strand n) i k := by
  rw [chord,Cuts.between_val hi hj,show j-i=k by omega]

end CatLib.Frobenius.Disk
