/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:45:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClosedIntegral

/-! # Removing a finite group of marking rotations from a pullback -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open groupCohomology Boundary Sphere Representation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (A : Rep.{0} ℂ G)


variable {F H : Type} [Group F] [Fintype F] [Group H]
    (ι : F × H →* G)

def average : Module.End ℂ A :=
  (Fintype.card F : ℂ)⁻¹ • ∑ k : F, A.ρ (ι (k,1))

def center (b : cocycles₁ A) : A :=
  (Fintype.card F : ℂ)⁻¹ • ∑ k : F, b (ι (k,1))

theorem average_apply (x : A) :
    average A ι x = (Fintype.card F : ℂ)⁻¹ • ∑ k : F, A.ρ (ι (k,1)) x := by
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply]

theorem average_fixes {x : A} (h : ∀ k, A.ρ (ι (k,1)) x = x) :
    average A ι x = x := by
  have hn : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average_apply,h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hn]

theorem average_flat (t : F × H) (x : A) :
    average A ι (A.ρ (ι t) x) = A.ρ (ι (1,t.2)) (average A ι x) := by
  have e (k : F) : A.ρ (ι (k,1)) (A.ρ (ι t) x) =
      A.ρ (ι (1,t.2)) (A.ρ (ι (k*t.1,1)) x) := by
    rw [← Module.End.mul_apply,← map_mul,← map_mul,← Module.End.mul_apply,
      ← map_mul,← map_mul,show (k,1)*t = (1,t.2)*(k*t.1,1) by ext <;> simp]
  have h := Equiv.sum_comp (Equiv.mulRight t.1) (fun k => A.ρ (ι (k,1)) x)
  simp only [Equiv.coe_mulRight] at h
  rw [average_apply,average_apply]
  simp only [e,← map_sum,h,map_smul]

theorem average_affine (b : cocycles₁ A) (t : F × H) :
    average A ι (b (ι t)) - b (ι (1,t.2)) =
      A.ρ (ι (1,t.2)) (center A ι b) - center A ι b := by
  have e (k : F) : A.ρ (ι (k,1)) (b (ι t)) =
      A.ρ (ι (1,t.2)) (b (ι (k*t.1,1))) + b (ι (1,t.2)) - b (ι (k,1)) := by
    have eq := congrArg (fun g => b (ι g)) (show (k,1)*t = (1,t.2)*(k*t.1,1) by ext <;> simp)
    rw [map_mul ι,map_mul ι,(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at eq
    exact eq_sub_iff_add_eq.mpr eq
  have h := Equiv.sum_comp (Equiv.mulRight t.1) (fun k => b (ι (k,1)))
  simp only [Equiv.coe_mulRight] at h
  have hn : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average_apply,center,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← map_sum,h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    smul_sub,smul_add,inv_smul_smul₀ hn,map_smul]
  abel

end CatLib.Frobenius.Hodge
