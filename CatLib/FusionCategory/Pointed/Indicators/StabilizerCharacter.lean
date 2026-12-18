/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:18:40 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.SubgroupTransport
public import CatLib.FusionCategory.Pointed.DoubleCosetStabilizer
public import Mathlib.LinearAlgebra.Trace

/-! # The stabilizer character with both subgroup actions -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open GroupTheoreticalCategory
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] {H : Subgroup G} (g : G)

/-- Degree needed on the right to bring the left translate back to g. -/
def back (s : stabilizerAt H g) : H :=
  ⟨g⁻¹*s.val.val⁻¹*g, (stabilizerAt H g).inv_mem s.property⟩

theorem back_slide (s : stabilizerAt H g) : s.val.val*g*(back g s).val = g := by
  unfold back
  dsimp only
  group

theorem back_mul (s t : stabilizerAt H g) : back g (s*t) = back g t * back g s := by
  apply Subtype.ext
  simp [back,mul_assoc]

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
universe u
variable {F k : Type u} [Group F] [Field k] [Finite F] {ω : F → F → F → kˣ}
    {h : IsAssociatorCocycle ω} {P : SubgroupDatum h} (M : Bimod P.alg P.alg)

variable (a : F)
local notation "S" => stabilizerAt P.H a

/-- The action (5.1) on the actual homogeneous component Mₐ. -/
def stabilizerAction (s : S) : fiber M a ≃ₗ[k] fiber M a :=
  (leftEquiv M s.val rfl).trans (rightEquiv M (back a s) (back_slide a s))

def character (s : S) : k := LinearMap.trace k _ (stabilizerAction M a s).toLinearMap

/-- Formula (5.2), with the associator in CatLib's direction. -/
def beta (s t : S) : kˣ :=
  P.ψ s.val t.val * P.ψ (back a t) (back a s) *
    ω ((s*t).val.val*a) (back a t) (back a s) /
    (ω s.val (t.val.val*a) (back a t) * ω s.val t.val a)

theorem action_mul (s t : S) (v : fiber M a) :
    stabilizerAction M a s (stabilizerAction M a t v) =
      ((beta (P := P) a s t : kˣ) : k) • stabilizerAction M a (s*t) v := by
  let x := s.val
  let y := t.val
  let u := back a s
  let w := back a t
  have p : x.val*(y.val*a) = (s*t).val.val*a := (mul_assoc ..).symm
  have q : (s*t).val.val*a*w.val = x.val*a := by
    rw [← p,mul_assoc,show y.val*a*w.val = a from back_slide a t]
  have r : (s*t).val.val*a*(w*u).val = a := by
    unfold w u
    rw [← back_mul]
    exact back_slide a _
  change right M u (back_slide a s) (left M x rfl
    (right M w (back_slide a t) (left M y rfl v))) =
    _ • right M (back a (s*t)) (back_slide a _) (left M (x*y) rfl v)
  apply smul_right_injective _ (Units.ne_zero (ω x (y.val*a) w))
  dsimp only
  rw [← right_smul,← middle_assoc M x w p q (back_slide a t) rfl,
    right_assoc M w u q (back_slide a s) r]
  apply smul_right_injective _ (Units.ne_zero (ω x y a))
  dsimp only
  rw [smul_comm (ω x y a : k) (ω _ _ _ : k), smul_comm (ω x y a : k) (P.ψ _ _ : k),
    ← right_smul, ← left_assoc M x y rfl p rfl, right_smul]
  have e := back_mul a s t
  unfold u w x y
  simp only [beta, e, smul_smul, Units.val_div_eq_div_val, Units.val_mul]
  congr 1
  field_simp

theorem beta_cocycle (ha : Nontrivial (fiber M a)) (s t u : S) :
    beta (P := P) a s t * beta (P := P) a (s*t) u =
      beta (P := P) a t u * beta (P := P) a s (t*u) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : fiber M a)
  have z := action_mul M a s t (stabilizerAction M a u v)
  rw [action_mul M a t u,action_mul M a (s*t) u,map_smul,action_mul,mul_assoc s t u,smul_smul,smul_smul] at z
  exact Units.ext (smul_left_injective k ((map_ne_zero_iff _
    (stabilizerAction M a (s*(t*u))).injective).mpr hv) z.symm)

end CatLib.GroupIndicator
