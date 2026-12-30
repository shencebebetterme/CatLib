/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:56:01 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.UnitScalars

/-! # The scalar gauge for near-group recouplings -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

/-- A convenient eliminator on the line labels and the exceptional label. -/
def cases {α : Type*} (f : G → α) (x : α) (a : I) : α :=
  if h : ∃ g, ℓ g = a then f h.choose else x

omit [Fintype I] [Fintype M] in
theorem cases_line {α : Type*} (f : G → α) (x : α) (g : G) :
    S.cases f x (ℓ g) = f g := by
  have h : ∃ a, ℓ a = ℓ g := ⟨g,rfl⟩
  rw [cases,dite_eq_left h,S.inj h.choose_spec]

omit [Fintype I] [Fintype M] in
theorem cases_star {α : Type*} (f : G → α) (x : α) : S.cases f x X = x := by
  rw [cases,dite_eq_right (not_exists.mpr S.ne)]

omit [Fintype I] [Fintype M] in
theorem line_unit {g : G} : ℓ g = N.unit ↔ g = 0 := by
  rw [← S.zero,S.line_eq]

/-- Normalize the pointed multiplication and the two exterior faces
with output equal to their invertible input. This leaves the whole
matrix group on the exceptional vertex free. -/
def scale (a b c : I) : kˣ :=
  S.cases
    (fun g => S.cases (fun h => (Units.mk0 (S.ggX R g h) (S.ggX_ne R g h))⁻¹) 1 b)
    (S.cases (fun g => Units.mk0 (S.XXg R g g * S.gXX R g g)
      (mul_ne_zero (S.XXg_ne R g g) (S.gXX_ne R g g)))
      (S.cases (fun g => (Units.mk0 (S.gXX R g g) (S.gXX_ne R g g))⁻¹) 1 c) b) a

local notation "σ" => N.slotScale (S.scale R)

theorem scale_gg (g h : G) :
    σ (ℓ g) (ℓ h) (ℓ (g+h)) u = (S.ggX R g h)⁻¹ := by
  by_cases a : g = 0
  · subst g
    simp [Rules.slotScale,S.zero,S.ggX_zero]
  by_cases b : h = 0
  · subst h
    simp [Rules.slotScale,S.zero,S.ggX_zero']
  simp [Rules.slotScale,S.line_unit,S.gg,a,b,scale,S.cases_line]

theorem scale_gx (g : G) : σ (ℓ g) X X u = 1 := by
  simp [Rules.slotScale,scale,S.cases_line,S.cases_star]

theorem scale_xg (g : G) : σ X (ℓ g) X u = S.XXg R g g * S.gXX R g g := by
  by_cases a : g = 0
  · subst g
    simp [Rules.slotScale,S.zero,S.XXg_zero,S.gXX_zero]
  simp [Rules.slotScale,S.line_unit,S.xg,a,S.star_ne_unit,scale,S.cases_line,S.cases_star]

theorem scale_xxg (g : G) : σ X X (ℓ g) u = (S.gXX R g g)⁻¹ := by
  simp [Rules.slotScale,S.xxg,S.star_ne_unit,scale,S.cases_line,S.cases_star]

end CatLib.FusionMultiplicity.NearGroup
