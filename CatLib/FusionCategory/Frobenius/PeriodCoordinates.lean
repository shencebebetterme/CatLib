/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:19:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NaturalPeriod
public import CatLib.FusionCategory.Frobenius.TreePeriods

/-! # From a period modulo endpoint choices to the interval cocycle

The entire primal fiber may be used in the interval calculation. The
map into the chains can factor through a quotient. Only the period
modulo endpoint ambiguity is prescribed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open groupCohomology Boundary TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {r : ℕ} (A : Rep.{0} ℂ (Ordered r 4))


namespace Normalization
variable {A} (N : Normalization A)

/-- Recover affine endpoint primitives for any representative of the period. -/
theorem primitives (hr : 0 < r) (b : cocycles₁ A) (ξ : A)
    (h : N.proj ξ = N.period b) :
    ∃ z : A, A.ρ (zero r) z - z = b (zero r) ∧
      A.ρ (one r) (z - ξ) - (z - ξ) = b (one r) := by
  obtain ⟨u,v,h₀,h₁,e⟩ := N.endpoints hr b
  obtain ⟨x,hx,y,hy,hd⟩ := Submodule.mem_sup.mp (N.diff ξ)
  rw [h,e] at hd
  have hx' : A.ρ (zero r) x = x := sub_eq_zero.mp hx
  have hy' : A.ρ (one r) y = y := sub_eq_zero.mp hy
  have he : u + x - ξ = v - y := by
    have hξ : ξ = x + y + (u - v) := (eq_sub_iff_add_eq.mp hd).symm
    rw [hξ]
    abel
  refine ⟨u+x,?_,?_⟩
  · rw [map_add,hx',add_sub_add_right_eq_sub,h₀]
  · rw [he,map_sub,hy',sub_sub_sub_cancel_right,h₁]

end Normalization

open CategoryTheory MonoidalCategory MonObj Hochschild

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (f : Ordered r 4 →* G)
    {C : Type*} [Category* C] [MonoidalCategory C] (B : C)
    [Preadditive C] [Linear ℂ C] (δ : B ⊗ B ⟶ B ⊗ B)

theorem coordinates (hr : 0 < r)
    (N : Normalization (pull (Rep.of σ.dual) f)) (b : cocycles₁ (Rep.of σ.dual))
    (ξ : ChainsThree B →ₗ[ℂ] ℂ) (embed : V →ₗ[ℂ] ChainsThree B)
    (h₀ : ∀ x, embed (σ (f (zero r)) x) = embed x ≫ twistZero B δ)
    (h₁ : ∀ x, embed (σ (f (one r)) x) = embed x ≫ twistOne B δ)
    (h : N.proj (ξ.comp embed) = N.period (restrict b f)) :
    Coordinates B δ ξ b f := by
  obtain ⟨z,hz,hw⟩ := N.primitives hr (restrict b f) (ξ.comp embed) h
  let τ : Representation ℂ (Ordered r 4) V := σ.comp f
  let d : Rep.{0} ℂ (Ordered r 4) := Rep.of τ.dual
  have act (g) (v : d) : d.ρ g v = σ.dual (f g) v := by
    apply LinearMap.ext
    intro x
    change v (σ (f g⁻¹) x) = v (σ (f g)⁻¹ x)
    rw [map_inv]
  let c : cocycles₁ d := ⟨fun g => b (f g) - (d.ρ g z - z),
    (mem_cocycles₁_iff _).mpr fun g k => by
      rw [map_mul,(mem_cocycles₁_iff b).mp b.2,map_mul,Module.End.mul_apply,map_sub,map_sub]
      rw [act g (b (f k))]
      abel⟩
  refine ⟨V,_,_,τ,embed,zero r,one r,∅,generate r,h₀,h₁,c,Set.empty_subset _,?_,?_,
    LinearMap.id,fun g v => act g v,z,?_⟩
  · change σ.dual (f (zero r)) z - z = b (f (zero r)) at hz
    change b (f (zero r)) - (d.ρ (zero r) z - z) = 0
    rw [act,hz,sub_self]
  · change σ.dual (f (one r)) (z - ξ.comp embed) - (z - ξ.comp embed) = b (f (one r)) at hw
    change b (f (one r)) - (d.ρ (one r) z - z) = ξ.comp embed - d.ρ (one r) (ξ.comp embed)
    rw [act,act,← hw,map_sub]
    abel
  · intro g
    change b (f g) = b (f g) - (d.ρ g z - z) + (σ.dual (f g) z - z)
    rw [act,sub_add_cancel]

end CatLib.Frobenius.Sphere.Four
