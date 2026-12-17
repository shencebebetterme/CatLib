/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:48:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreePeriods

/-! # Changing the path to a four-point slice

The chain functional and the representation used in interval coordinates
stay the same. Only the inclusion of the dual and the affine origin change.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology CategoryTheory MonoidalCategory MonObj Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G H : Type} [Group G] [Group H] {A : Rep.{0} ℂ G}
    {C : Type*} [Category* C] [MonoidalCategory C] {B : C}
    [Preadditive C] [Linear ℂ C] {δ : B ⊗ B ⟶ B ⊗ B}
    {ξ : ChainsThree B →ₗ[ℂ] ℂ} {b : cocycles₁ A} {f k : H →* G}

theorem Coordinates.changePath (h : Coordinates B δ ξ b f)
    (a : G) (ha : ∀ g, a * f g = k g * a) : Coordinates B δ ξ b k := by
  obtain ⟨V,add,mod,ρ,embed,g₀,g₁,frames,gen,h₀,h₁,c,triv,c₀,c₁,i,hi,y,hy⟩ := h
  have act (g) (v : A) : A.ρ a (A.ρ (f g) v) = A.ρ (k g) (A.ρ a v) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,ha,map_mul]
  refine ⟨V,add,mod,ρ,embed,g₀,g₁,frames,gen,h₀,h₁,c,triv,c₀,c₁,
    (A.ρ a).comp i,fun g v => ?_,A.ρ a y - b a,fun g => ?_⟩
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,hi,act]
  · have e := congrArg (fun x => b x) (ha g)
    rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at e
    rw [eq_sub_iff_add_eq'.mpr e.symm,hy,map_add,map_sub,act,map_sub,LinearMap.comp_apply]
    abel

end CatLib.Frobenius.Boundary
