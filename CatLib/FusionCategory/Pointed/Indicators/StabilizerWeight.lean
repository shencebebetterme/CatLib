/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:19:46 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.StabilizerCharacter
public import CatLib.FusionCategory.Pointed.Indicators.SubgroupMultiplicity

/-! # Comparison of the transport trace with the stabilizer character -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open GroupTheoreticalCategory SubgroupMaps
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Fintype G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} {P : SubgroupDatum h} (M : Bimod P.alg P.alg)

variable (g : G) (x : P.H) (s : stabilizerAt P.H g)
local notation "w" => back g s
local notation "z" => s.val.val

omit [Fintype G] in
theorem back_shift (p : g*x.val*z=z*(g*x.val)) : w*x*s.val = x := by
  apply Subtype.ext
  change g⁻¹*z⁻¹*g*x.val*z = x.val
  rw [mul_assoc (g⁻¹*_)]
  simp only [mul_assoc] at p ⊢
  rw [p]
  group

/-- The correction factor before the pentagon or a gauge is used. -/
def correction : kˣ :=
  (ω z g x * ω (z*g) w x * P.ψ (w) x *
    ω (z*g) (w*x) z * P.ψ (w*x) s.val)⁻¹

theorem right_character (p : g*x.val*z=z*(g*x.val)) (v : fiber M g) :
    ((correction (P := P) g x s : kˣ) : k) • right M s.val rfl (right M x rfl (stabilizerAction M g s v)) =
      left M s.val p.symm (right M x rfl v) := by
  have b : z*g*(w*x).val = g*x.val := by rw [Subgroup.coe_mul, ← mul_assoc,back_slide]
  have d : z*g*(w*x*s.val).val = g*x.val*z := by
    rw [Subgroup.coe_mul,← mul_assoc,b]
  change ((correction (P := P) g x s : kˣ) : k) • right M s.val rfl (right M x rfl
    (right M (w) (back_slide g s) (left M s.val rfl v))) = _
  rw [right_assoc M (w) x (back_slide g s) rfl b,
    right_smul,right_smul,right_assoc M (w*x) s.val b rfl d]
  have e : z*g*x.val = g*x.val*z := by rw [mul_assoc,p]
  have u : right M (w*x*s.val) d (left M s.val rfl v) =
      right M x e (left M s.val rfl v) := by
    generalize w*x*s.val = a at d ⊢
    -- equality of the subgroup elements identifies both degree witnesses
    have hxa : a = x := by
      apply Subtype.ext
      exact mul_left_cancel (d.trans e.symm)
    subst a
    rfl
  rw [u,middle_assoc M s.val x rfl e rfl p.symm]
  simp only [correction,Subgroup.coe_mul,smul_smul,← Units.val_mul]
  rw [show (ω z g x * ω (z*g) w x * P.ψ (w) x * ω (z*g) (w*x) z * P.ψ (w*x) s.val)⁻¹ *
      (ω (z*g) w x * (P.ψ (w) x * (ω (z*g) (w*x) z * (P.ψ (w*x) s.val * ω z g x)))) = 1 by
        apply inv_mul_eq_one.mpr; ac_rfl,Units.val_one,one_smul]

theorem inverseCharacter_eq (p : g*x.val*z=z*(g*x.val)) :
    inverseCharacter (P := P) M (g*x.val) s.val =
      ((correction (P := P) g x s : kˣ) : k) * character M g s := by
  rw [inverseCharacter,dite_eq_left p,character,← smul_eq_mul (α := k),← map_smul]
  symm
  refine trace_of_intertwiner (rightEquiv M x (rfl : g*x.val = _)) _ _ fun v => ?_
  apply (transport M s.val p).injective
  change transport M s.val p (right M x rfl (((correction (P := P) g x s : kˣ) : k) • stabilizerAction M g s v)) =
    transport M s.val p ((transport M s.val p).symm (right M x rfl v))
  rw [LinearEquiv.apply_symm_apply]
  apply left_injective M s.val p.symm
  change left M s.val p.symm (transport M s.val p _) = left M s.val p.symm _
  rw [left_transport,right_smul,right_smul]
  exact right_character M g x s p v

end CatLib.GroupIndicator
