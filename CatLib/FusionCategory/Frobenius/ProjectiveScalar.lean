/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:57:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankThreeCentralizer

/-! # The projective action on the endomorphism space -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module RankOneUpdate
set_option backward.isDefEq.respectTransparency false

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

abbrev projectiveAction : G →* (End ℂ (End ℂ V))ˣ := (ρ.linHom ρ).toHomUnits

theorem projective_one {g : G} : projectiveAction ρ g = 1 ↔ Scalar (ρ g) := by
  constructor
  · intro e
    have central : ρ g ∈ Set.center (End ℂ V) := by
      apply Semigroup.mem_center_iff.mpr
      intro X
      have t : ρ g * (X * ρ g⁻¹) = X := congrArg (fun f => (Units.val f) X) e
      have u := congrArg (fun f => f * ρ g) t
      simp only [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at u
      exact u.symm
    obtain ⟨z,_,hz⟩ := End.mem_center_iff.mp central
    exact ⟨z,hz⟩
  rintro ⟨z,hz⟩
  apply Units.ext
  apply LinearMap.ext
  intro X
  change ρ g * (X * ρ g⁻¹) = X
  have e : Commute (ρ g) X := hz.symm ▸ (Commute.one_left X).smul_left z
  rw [← mul_assoc,e.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem projective_eq {g h : G} :
    projectiveAction ρ g = projectiveAction ρ h ↔ Scalar (ρ (g*h⁻¹)) := by
  rw [← projective_one,map_mul,map_inv,mul_inv_eq_one]

end CatLib.Frobenius.External
