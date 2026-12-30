/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:17:07 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.CoreValues
public import CatLib.FusionCategory.NearGroup.WeylEquality

/-! # Reconstruction from one free nonzero coordinate -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Basic

theorem free_eq {R T : Data} {η θ : ℂ} (h : Positioned R .basic η) (k : Positioned T .basic θ)
    (v : vac R = vac T) (z : zeta R = zeta T) (f : point R 21 = point T 21) :
    ∀ i, free i = true → point R i = point T i := by
  have g := k.balanced
  rw [← v,← z] at g
  obtain ⟨a,b,c,d,e,_,u,w⟩ := h.balanced.equal_coordinates g h.cubic f
  intro i p
  have r : point R 0 = point T 0 := rfl
  simp only [free,Bool.or_eq_true,beq_iff_eq] at p
  grind

private theorem span_eq {z η : ℂ} {x y : ℕ → ℂ} (a : ∀ i, free i = true → x i = y i)
    (r : LRow) (s : r.all (fun p => free p.1) = true) :
    Row.dot z η x r = Row.dot z η y r := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨i,v⟩
    simp only [List.all_cons,Bool.and_eq_true] at s
    rw [Row.dot_cons,Row.dot_cons,a i s.1,ih s.2]

namespace Positioned
variable {R T : Data} {η θ : ℂ} (h : Positioned R .basic η) (k : Positioned T .basic θ)
  (v : vac R = vac T) (z : zeta R = zeta T) (f : point R 21 = point T 21)
include h

theorem with_root (p : θ^3 = zeta R) : Positioned R .basic θ :=
  ⟨h.toStandard,h.valid,p,h.diagonal,by simpa [Choice.rotation,Choice.basic] using h.turn,h.pairing⟩

include k v z f

theorem core_eq : S.reducedCore R coord = S.reducedCore T coord := by
  have q := k.with_root (h.root.trans z)
  have p := free_eq h k v z f
  funext i d e l m
  let u : Address := (i,d,e,l,m)
  have w := span_eq (z:=zeta R) (η:=η) p _ (spans u)
  rw [eliminate.forms_eq h verified,z,eliminate.forms_eq q verified,
    point_variable,point_variable,coeff,coeff,← v] at w
  exact mul_left_cancel₀ (inv_ne_zero h.vac) w

theorem unique : R = T := by
  refine h.toWeylForm.ext k.toWeylForm h.vac v ?_ ?_ ?_ ?_ (core_eq h k v z f)
  · funext a b
    rw [h.pair,k.pair]
    exact congrArg (fun w => phase w (a*b)) z
  · funext a
    change act R a = act T a
    rw [act_formula h.toStandard h.diagonal,act_formula k.toStandard k.diagonal,z]
  · change rot R = rot T
    rw [h.turn,k.turn,z]
    simp [Choice.rotation,Choice.basic]
  · exact h.pairing.trans k.pairing.symm

end Positioned

end CatLib.IzumiXu.Classification.Double
