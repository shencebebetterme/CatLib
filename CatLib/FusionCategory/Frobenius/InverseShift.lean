/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:51:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShiftedTraces

/-! # Integral coefficients for inverses of rank-one perturbations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

structure ReflectionData (g : (End ℂ V)ˣ) where
  c : ℂ
  X : End ℂ V
  rank : RankOneOrZero X
  eq : g.val = X + c • 1
  nz : c ≠ 0
  integral : IsIntegral ℤ c
  inv : IsIntegral ℤ c⁻¹
  trace : IsIntegral ℤ (LinearMap.trace ℂ V (g⁻¹).val)

namespace ReflectionData

variable {g h : (End ℂ V)ˣ} (p : ReflectionData g) (q : ReflectionData h)

omit [FiniteDimensional ℂ V] in
theorem commute (c : Commute g h) : Commute p.X q.X := by
  have u : Commute g.val h.val := congrArg Units.val c.eq
  rw [p.eq,q.eq] at u
  exact commute_deviations u

theorem inverse : ∃ t : ℂ, IsIntegral ℤ t ∧ p.c • (g⁻¹).val = 1 + t • p.X := by
  let Z := (g⁻¹).val * p.X
  have eq : Z + p.c • (g⁻¹).val = 1 := by
    have e := g.inv_mul
    change (g⁻¹).val * g.val = 1 at e
    rwa [p.eq,mul_add,mul_smul_comm,mul_one] at e
  have iz : IsIntegral ℤ (tr Z) := by
    rw [eq_sub_of_add_eq eq,map_sub,map_smul,smul_eq_mul,LinearMap.trace_one]
    exact (isIntegral_natCast _).sub (p.integral.mul p.trace)
  have e : p.X * Z = tr Z • p.X := by
    obtain ⟨x,f,a⟩ := p.rank
    unfold Z
    rw [a,show (g⁻¹).val * f.smulRight x = f.smulRight ((g⁻¹).val x) by
      ext y; simp [End.mul_apply],LinearMap.trace_smulRight]
    ext y
    simp only [End.mul_apply,LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply]
    exact smul_comm _ _ _
  have u : p.c • Z = p.X - tr Z • p.X := by
    apply eq_sub_of_add_eq'
    rw [← e,← show (p.X + p.c • 1) * Z = p.X * Z + p.c • Z by
      rw [add_mul,smul_mul_assoc,one_mul],← p.eq]
    unfold Z
    rw [← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  refine ⟨-(p.c⁻¹ * (1-tr Z)),(p.inv.mul (isIntegral_one.sub iz)).neg,?_⟩
  rw [neg_smul,← sub_eq_add_neg,mul_smul,sub_smul,one_smul,← u,inv_smul_smul₀ p.nz]
  exact eq_sub_of_add_eq' eq

theorem product (zero : p.X * q.X = 0) :
    ∃ t : ℂ, IsIntegral ℤ t ∧ p.c • ((g⁻¹).val * h.val) = (q.X + t • p.X) + q.c • 1 := by
  obtain ⟨u,iu,e⟩ := p.inverse
  refine ⟨u*q.c,iu.mul q.integral,?_⟩
  rw [← smul_mul_assoc,e,q.eq,add_mul,one_mul,smul_mul_assoc,mul_add,zero,
    mul_smul_comm,mul_one,zero_add,mul_smul]
  abel

end ReflectionData
end CatLib.Frobenius.RankOneUpdate
