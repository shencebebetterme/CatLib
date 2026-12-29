/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:44:07 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Slides

/-! # Simultaneous linear combinations with one last crossing or projector -/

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

abbrev Reln (Y : C) (Y' : D) := (Y ⟶ Y) → (Y' ⟶ Y') → Prop

structure Joint (P : Reln Y Y') : Prop where
  id : P (𝟙 Y) (𝟙 Y')
  comp : ∀ {a b a' b'}, P a a' → P b b' → P (a ≫ b) (a' ≫ b')
  add : ∀ {a b a' b'}, P a a' → P b b' → P (a + b) (a' + b')
  smul : ∀ (c : ℂ) {a a'}, P a a' → P (c • a) (c • a')

inductive Step (s : LocalRule p X σ) (t : LocalRule p X' σ) (R : Reln (Y ⊗ X) (Y' ⊗ X')) :
    Reln ((Y ⊗ X) ⊗ X) ((Y' ⊗ X') ⊗ X') where
  | up {a a'} : R a a' → Step s t R (a ▷ X) (a' ▷ X')
  | over {a a' b b'} : R a a' → R b b' →
      Step s t R (a ▷ X ≫ s.g Y ≫ b ▷ X) (a' ▷ X' ≫ t.g Y' ≫ b' ▷ X')
  | cut {a a' b b'} : R a a' → R b b' →
      Step s t R (a ▷ X ≫ s.e Y ≫ b ▷ X) (a' ▷ X' ≫ t.e Y' ≫ b' ▷ X')
  | add {f f' h h'} : Step s t R f f' → Step s t R h h' → Step s t R (f+h) (f'+h')
  | smul (c : ℂ) {f f'} : Step s t R f f' → Step s t R (c • f) (c • f')

namespace Step

variable {R : Reln (Y ⊗ X) (Y' ⊗ X')}
    {a b : (Y ⊗ X) ⟶ (Y ⊗ X)} {a' b' : (Y' ⊗ X') ⟶ (Y' ⊗ X')}
    {f h : ((Y ⊗ X)) ⊗ X ⟶ ((Y ⊗ X)) ⊗ X} {f' h' : ((Y' ⊗ X')) ⊗ X' ⟶ ((Y' ⊗ X')) ⊗ X'}

theorem sub (v : Step s t R f f') (w : Step s t R h h') :
    Step s t R (f-h) (f'-h') := by
  simpa [sub_eq_add_neg] using v.add (w.smul (-1))

theorem pre (v : Step s t R f f') (P : Joint R) (u : R a a') :
    Step s t R (a ▷ X ≫ f) (a' ▷ X' ≫ f') := by
  induction v with
  | up b => simpa only [comp_whiskerRight] using
      (up (s:=s) (t:=t) (P.comp u b))
  | over b c => simpa only [comp_whiskerRight,assoc] using
      (over (s:=s) (t:=t) (P.comp u b) c)
  | cut b c => simpa only [comp_whiskerRight,assoc] using
      (cut (s:=s) (t:=t) (P.comp u b) c)
  | add _ _ i j => rw [Preadditive.comp_add,Preadditive.comp_add]; exact i.add j
  | smul c _ i => rw [Linear.comp_smul,Linear.comp_smul]; exact i.smul c

theorem post (v : Step s t R f f') (P : Joint R) (u : R a a') :
    Step s t R (f ≫ a ▷ X) (f' ≫ a' ▷ X') := by
  induction v with
  | up b => simpa only [comp_whiskerRight] using
      (up (s:=s) (t:=t) (P.comp b u))
  | over b c => simpa only [comp_whiskerRight,assoc] using
      (over (s:=s) (t:=t) b (P.comp c u))
  | cut b c => simpa only [comp_whiskerRight,assoc] using
      (cut (s:=s) (t:=t) b (P.comp c u))
  | add _ _ i j => rw [Preadditive.add_comp,Preadditive.add_comp]; exact i.add j
  | smul c _ i => rw [Linear.smul_comp,Linear.smul_comp]; exact i.smul c

theorem id (P : Joint R) : Step s t R (𝟙 _) (𝟙 _) := by
  simpa only [id_whiskerRight] using (up (s:=s) (t:=t) P.id)

theorem cross (P : Joint R) : Step s t R G G' := by
  simpa only [id_whiskerRight,id_comp,comp_id] using (over (s:=s) (t:=t) P.id P.id)

theorem proj (P : Joint R) : Step s t R E E' := by
  simpa only [id_whiskerRight,id_comp,comp_id] using (cut (s:=s) (t:=t) P.id P.id)

theorem inv (P : Joint R) : Step s t R (s.inverse Y) (t.inverse Y') := by
  unfold LocalRule.inverse
  exact (((cross P).sub ((id P).smul _)).sub ((proj P).smul _)).smul _

theorem traces (P : Joint R) (same : ∀ a a', R a a' →
    pivotalScalarTrace ℂ s.pivot (U) a = pivotalScalarTrace ℂ t.pivot (V) a')
    (v : Step s t R f f') :
    pivotalScalarTrace ℂ s.pivot ((U) ⊗ X) f = pivotalScalarTrace ℂ t.pivot ((V) ⊗ X') f' := by
  induction v with
  | up u => rw [s.free,t.free,same _ _ u]
  | over u v =>
    rw [s.cyclic,t.cyclic,assoc,assoc,← comp_whiskerRight,← comp_whiskerRight,
      s.crossing,t.crossing,same _ _ (P.comp v u)]
  | cut u v =>
    rw [s.cyclic,t.cyclic,assoc,assoc,← comp_whiskerRight,← comp_whiskerRight,
      s.vacuum,t.vacuum,same _ _ (P.comp v u)]
  | add _ _ i j => rw [map_add,map_add,i,j]
  | smul c _ i => rw [map_smul,map_smul,i]

end Step
end CatLib.BraidTower
