/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:00:24 +08:00
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import CatLib.FusionCategory.Frobenius.ProductSlices
public import CatLib.FusionCategory.Frobenius.FixedLift

/-! # Gluing two primitives with a lifting property on just one factor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology Constituent
set_option backward.isDefEq.respectTransparency false

variable {G H K : Type} [Group G] [Group H] [Group K]
    {A : Rep.{0} ℂ G} (b : cocycles₁ A)
    (f : H →* G) (g : K →* G) (comm : ∀ h k, Commute (f h) (g k))

include comm in
theorem common_primitive (lift : FixedLift (A.ρ.comp g))
    (hl : TrivialAlong b f) (hr : TrivialAlong b g) :
    ∃ z, (∀ h, f h ∈ TwistQuotient.fixesNegative b z) ∧
      (∀ k, g k ∈ TwistQuotient.fixesNegative b z) := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  let U : Subrepresentation (A.ρ.comp g) := {
    toSubmodule := {
      carrier := {v | ∀ h, A.ρ (f h) v = v}
      zero_mem' := fun _ => map_zero _
      add_mem' := fun {v u} hv hu h => by rw [map_add,hv h,hu h]
      smul_mem' := fun t v hv h => by rw [map_smul,hv h] }
    apply_mem_toSubmodule := by
      intro k v hv h
      change A.ρ (f h) (A.ρ (g k) v) = A.ρ (g k) v
      rw [← Module.End.mul_apply,← map_mul,(comm h k).eq,map_mul,Module.End.mul_apply,hv h] }
  have shift (k) : (A.ρ.comp g) k (y-x) - (y-x) ∈ U := by
    have he : A.ρ (g k) (y-x) - (y-x) = -defect b x (g k) := by
      rw [map_sub,sub_sub_sub_comm,hy,defect,neg_sub]
    intro h
    change A.ρ (f h) (A.ρ (g k) (y-x) - (y-x)) = A.ρ (g k) (y-x) - (y-x)
    rw [he,map_neg,defect_fixed b x (comm h k).eq (hx h)]
  obtain ⟨v,hv,fix⟩ := lift U (y-x) shift
  refine ⟨y-v,fun h => ?_,fun k => ?_⟩
  · have hfix : A.ρ (f h) (v-(y-x)) = v-(y-x) := hv h
    change A.ρ (f h) (y-v) - (y-v) = b (f h)
    rw [show y-v = x-(v-(y-x)) by abel,map_sub,hfix,sub_sub_sub_cancel_right,hx]
  · have hfix : A.ρ (g k) v = v := fix k
    change A.ρ (g k) (y-v) - (y-v) = b (g k)
    rw [map_sub,hfix,sub_sub_sub_cancel_right,hy]

theorem product_lift (lift : FixedLift (A.ρ.comp g))
    (hl : TrivialAlong b f) (hr : TrivialAlong b g) :
    TrivialAlong b (f.noncommCoprod g comm) := by
  obtain ⟨z,hz,hz'⟩ := common_primitive b f g comm lift hl hr
  exact ⟨z,fun p => (TwistQuotient.fixesNegative b z).mul_mem (hz p.1) (hz' p.2)⟩

end CatLib.Frobenius.Boundary
