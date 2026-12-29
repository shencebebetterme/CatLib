/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:46:28 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Reduction

/-! # Comparison of the traces on the two towers -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X σ} {t : Skein p X' σ}
open Skein
open TensorLink
variable {n : ℕ}

def Scalars (Y : C) (Y' : D) : Reln Y Y' :=
  fun a a' => ∃ c : ℂ, a = c • 𝟙 Y ∧ a' = c • 𝟙 Y'

theorem Scalars.joint : Joint (Scalars Y Y') where
  id := ⟨1,by rw [one_smul],by rw [one_smul]⟩
  comp := by
    rintro _ _ _ _ ⟨c,rfl,rfl⟩ ⟨d,rfl,rfl⟩
    exact ⟨c*d,by rw [Linear.smul_comp,id_comp,smul_smul],
      by rw [Linear.smul_comp,id_comp,smul_smul]⟩
  add := by
    rintro _ _ _ _ ⟨c,rfl,rfl⟩ ⟨d,rfl,rfl⟩
    exact ⟨c+d,(add_smul ..).symm,(add_smul ..).symm⟩
  smul := by
    rintro c _ _ ⟨d,rfl,rfl⟩
    exact ⟨c*d,smul_smul ..,smul_smul ..⟩

def Both (s : Skein p X σ) (t : Skein p X' σ) : ∀ n, Reln (tower X n) (tower X' n)
  | 0 => Scalars _ _
  | 1 => Scalars _ _
  | n+2 => Step s t (Y:=tower X n) (Y':=tower X' n) (Both s t (n+1))

namespace Both

theorem joint (s : Skein p X σ) (t : Skein p X' σ) (n : ℕ) : Joint (Both s t n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => exact Scalars.joint
    | 2 =>
      refine Step.joint (R:=Scalars _ _) (Y:=tower X 0) (Y':=tower X' 0)
        Scalars.joint ?_
      rintro _ _ ⟨c,rfl,rfl⟩
      exact (Step.Test.one Scalars.joint).smul c
    | n+3 =>
      exact Step.again (R:=Both s t (n+1)) (Y:=tower X n) (Y':=tower X' n)
        (ih _ (by omega)) (ih (n+2) (by omega))

theorem up {f f'} (h : Both s t n f f') : Both s t (n+1) (f ▷ X) (f' ▷ X') := by
  cases n with
  | zero =>
    obtain ⟨c,rfl,rfl⟩ := h
    exact ⟨c,by rw [smul_whiskerRight,id_whiskerRight]; rfl,
      by rw [smul_whiskerRight,id_whiskerRight]; rfl⟩
  | succ n => exact Step.up (Y:=tower X n) (Y':=tower X' n) h

theorem cross (s : Skein p X σ) (t : Skein p X' σ) (n : ℕ) :
    Both s t (n+2) (g X (tower X n)) (g X' (tower X' n)) :=
  Step.cross (Y:=tower X n) (Y':=tower X' n) (joint s t (n+1))

theorem proj (s : Skein p X σ) (t : Skein p X' σ) (n : ℕ) :
    Both s t (n+2) (s.e (tower X n)) (t.e (tower X' n)) :=
  Step.proj (Y:=tower X n) (Y':=tower X' n) (joint s t (n+1))

theorem traces {f f'} (h : Both s t n f f') :
    ribbonTrace ℂ s.ribbon (tower X n) f = ribbonTrace ℂ t.ribbon (tower X' n) f' := by
  induction n with
  | zero =>
    obtain ⟨c,rfl,rfl⟩ := h
    rw [map_smul,map_smul,tower,tower,ribbonTrace_tensorUnit,ribbonTrace_tensorUnit]
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨c,rfl,rfl⟩ := h
      rw [map_smul,map_smul,tower,tower,tower,tower,← id_whiskerRight,← id_whiskerRight,
        s.free,t.free,ribbonTrace_tensorUnit,ribbonTrace_tensorUnit]
    | succ n =>
      exact Step.traces (Y:=tower X n) (Y':=tower X' n) (joint s t (n+1))
        (fun _ _ v => ih v) h

end Both
end CatLib.BraidTower
