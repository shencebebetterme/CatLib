/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:45:17 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Pairs

/-! # Closure of simultaneous normal forms under composition -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : LocalRule p X σ} {t : LocalRule p X' σ}
open LocalRule
local notation "U" => Y ⊗ X
local notation "V" => Y' ⊗ X'
local notation "G" => s.g Y
local notation "G'" => t.g Y'
local notation "E" => s.e Y
local notation "E'" => t.e Y'

namespace Step
variable {R : Reln (Y ⊗ X) (Y' ⊗ X')}
    {a b : (Y ⊗ X) ⟶ (Y ⊗ X)} {a' b' : (Y' ⊗ X') ⟶ (Y' ⊗ X')}
    {f h : ((Y ⊗ X)) ⊗ X ⟶ ((Y ⊗ X)) ⊗ X} {f' h' : ((Y' ⊗ X')) ⊗ X' ⟶ ((Y' ⊗ X')) ⊗ X'}

def Test (s : LocalRule p X σ) (t : LocalRule p X' σ) (R : Reln (Y ⊗ X) (Y' ⊗ X'))
    (a : Y ⊗ X ⟶ Y ⊗ X) (a' : Y' ⊗ X' ⟶ Y' ⊗ X') : Prop :=
  Step s t R (s.g Y ≫ a ▷ X ≫ s.g Y) (t.g Y' ≫ a' ▷ X' ≫ t.g Y') ∧
  Step s t R (s.g Y ≫ a ▷ X ≫ s.e Y) (t.g Y' ≫ a' ▷ X' ≫ t.e Y')

theorem Test.add (u : Test s t R a a') (v : Test s t R b b') :
    Test s t R (a+b) (a'+b') := by
  unfold Test
  simp only [add_whiskerRight,Preadditive.add_comp,Preadditive.comp_add]
  exact ⟨u.1.add v.1,u.2.add v.2⟩

theorem Test.smul (c : ℂ) (u : Test s t R a a') :
    Test s t R (c • a) (c • a') := by
  unfold Test
  simp only [smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
  exact ⟨u.1.smul _,u.2.smul _⟩

theorem Test.one (P : Joint R) : Test s t R (𝟙 _) (𝟙 _) := by
  unfold Test
  simp only [id_whiskerRight,id_comp]
  constructor
  · rw [s.quad,t.quad]
    exact (((id P).smul _).add ((cross P).smul _)).add ((proj P).smul _)
  by_cases z : p.twist = 0
  · have l := s.unit_cross Y
    have r := t.unit_cross Y'
    rw [z,zero_smul] at l r
    rw [← l,← r,comp_zero,comp_zero]
    simpa only [zero_smul] using (id (s:=s) (t:=t) P).smul 0
  have c := (proj (s:=s) (t:=t) P).smul p.twist⁻¹
  rw [← s.unit_cross,← t.unit_cross,inv_smul_smul₀ z,inv_smul_smul₀ z,
    ← s.cross_unit,← t.cross_unit] at c
  exact c

theorem Test.pre (v : Test s t R a a') (P : Joint R)
    {b : Y ⟶ Y} {b' : Y' ⟶ Y'} (w : R (b ▷ X) (b' ▷ X')) :
    Test s t R (b ▷ X ≫ a) (b' ▷ X' ≫ a') := by
  have nat : (b ▷ X) ▷ X ≫ G = G ≫ (b ▷ X) ▷ X := last_natural b s.operator
  have nat' : (b' ▷ X') ▷ X' ≫ G' = G' ≫ (b' ▷ X') ▷ X' := last_natural b' t.operator
  unfold Test
  simp only [comp_whiskerRight,assoc,← reassoc_of% nat,← reassoc_of% nat']
  exact ⟨v.1.pre P w,v.2.pre P w⟩

theorem Test.post (v : Test s t R a a') (P : Joint R)
    {b : Y ⟶ Y} {b' : Y' ⟶ Y'} (w : R (b ▷ X) (b' ▷ X')) :
    Test s t R (a ≫ b ▷ X) (a' ≫ b' ▷ X') := by
  have nat : (b ▷ X) ▷ X ≫ G = G ≫ (b ▷ X) ▷ X := last_natural b s.operator
  have nat' : (b' ▷ X') ▷ X' ≫ G' = G' ≫ (b' ▷ X') ▷ X' := last_natural b' t.operator
  have ne : (b ▷ X) ▷ X ≫ E = E ≫ (b ▷ X) ▷ X := last_natural b _
  have ne' : (b' ▷ X') ▷ X' ≫ E' = E' ≫ (b' ▷ X') ▷ X' := last_natural b' _
  unfold Test
  simp only [comp_whiskerRight,assoc,nat,nat',ne,ne']
  exact ⟨by simpa only [assoc] using v.1.post P w,by simpa only [assoc] using v.2.post P w⟩

variable (P : Joint R) (test : ∀ a a', R a a' → Test s t R a a')
include P test

theorem mul_cross (v : Step s t R f f') : Step s t R (G ≫ f) (G' ≫ f') := by
  induction v with
  | up u => exact (cross P).post P u
  | over a b => simpa only [assoc] using (test _ _ a).1.post P b
  | cut a b => simpa only [assoc] using (test _ _ a).2.post P b
  | add _ _ i j => rw [Preadditive.comp_add,Preadditive.comp_add]; exact i.add j
  | smul c _ i => rw [Linear.comp_smul,Linear.comp_smul]; exact i.smul _

theorem mul_proj (v : Step s t R f f') : Step s t R (E ≫ f) (E' ≫ f') := by
  have u := mul_cross P test v
  have w := ((mul_cross P test u).sub (v.smul σ.constant)).sub (u.smul p.linear)
  have l := congrArg (fun z => z ≫ f) (s.reduce Y)
  have l' := congrArg (fun z => z ≫ f') (t.reduce Y')
  simp only [Preadditive.sub_comp,assoc,id_comp,Linear.smul_comp] at l l'
  rw [l,l'] at w
  simpa only [inv_smul_smul₀ s.active] using w.smul p.vacuum⁻¹

theorem joint : Joint (Step s t R) where
  id := id P
  add := add
  smul := smul
  comp := by
    intro f h f' h' v w
    induction v with
    | up u => exact w.pre P u
    | over a b =>
      simpa only [assoc] using (mul_cross P test (w.pre P b)).pre P a
    | cut a b =>
      simpa only [assoc] using (mul_proj P test (w.pre P b)).pre P a
    | add _ _ i j => rw [Preadditive.add_comp,Preadditive.add_comp]; exact i.add j
    | smul c _ i => rw [Linear.smul_comp,Linear.smul_comp]; exact i.smul _

end Step
end CatLib.BraidTower
