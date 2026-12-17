/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:40:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FramePrimitive
public import CatLib.FusionCategory.Frobenius.TrianglePresentation

/-! # Correcting the endpoint lifts by commuting rotations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open groupCohomology Boundary TwistQuotient
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {A : Rep.{0} ℂ G} {r : ℕ}
    (b : cocycles₁ A) (f : Ordered r 4 →* G)

theorem along_iff :
    TrivialAlong b f ↔ ∃ x, f (zero r) ∈ fixesNegative b x ∧ f (one r) ∈ fixesNegative b x := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,h _,h _⟩
  · rintro ⟨x,h₀,h₁⟩
    apply (trivialAlong_iff b f).mpr
    apply coboundary_on_generators (restrict b f) x _ (generate r)
    rintro _ (rfl|rfl|h)
    · exact h₀
    · exact h₁
    · exact h.elim

/-- Two independent changes of frame in the centralizer of the moving sphere. -/
structure Frames (u v : G) : Prop where
  left : u ^ r = 1
  right : v ^ r = 1
  commute : Commute u v
  fst : ∀ x, Commute (f x) u
  snd : ∀ x, Commute (f x) v

namespace Frames
variable {f} {u v : G} (h : Frames f u v)

include h in
theorem lift :
    ∃! k : Ordered r 4 →* G, k (zero r) = f (zero r) * u ∧ k (one r) = f (one r) * v := by
  obtain ⟨p,q,s⟩ := (triangle_iff r _ _).mp ⟨f,rfl,rfl⟩
  apply hom_of_triangle
  · rw [(h.fst _).mul_pow,p,h.left,one_mul]
  · rw [(h.snd _).mul_pow,q,h.right,one_mul]
  · have e : Commute (f (zero r) * f (one r)) (u*v) := by
      rw [← map_mul]
      exact (h.fst _).mul_right (h.snd _)
    rw [mul_assoc,← mul_assoc u,(h.fst (one r)).symm.eq,mul_assoc _ u,
      ← mul_assoc,e.mul_pow,s,h.commute.mul_pow,h.left,h.right,one_mul,one_mul]

include h in
theorem trivial_iff (hr : 0 < r) (k : Ordered r 4 →* G)
    (h₀ : k (zero r) = f (zero r) * u) (h₁ : k (one r) = f (one r) * v) :
    TrivialAlong b k ↔ TrivialAlong b f := by
  rw [along_iff,along_iff,h₀,h₁]
  exact adjust_pair_iff b hr u v h.left h.right h.commute (h.fst _) (h.snd _)
    (h.fst _) (h.snd _)

end Frames
end CatLib.Frobenius.Sphere.Four
