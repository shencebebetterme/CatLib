/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:44:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalSection
public import CatLib.FusionCategory.Frobenius.FramedPeriods

/-! # Comparing canonical representatives along two four-point charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open groupCohomology Boundary Sphere Representation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (A : Rep.{0} ℂ G)


open Four TwistQuotient

variable {A}
theorem compare_interval {B D : Rep.{0} ℂ (Ordered r 4)}
    (ω : Interval B) (η : Interval D) (e : Bool → Bool) (f : Ordered r 4 →* Ordered r 4)
    (u : B →ₗ[ℂ] D) (b : cocycles₁ B) (c : cocycles₁ D)
    (natural : Preserves ω.toIntegral η.toIntegral e f u)
    (lin : ∀ g x, u (B.ρ (f g) x) = D.ρ g (u x)) (z : D)
    (h₀ : u (b (f (zero r))) - c (zero r) = D.ρ (zero r) z - z)
    (h₁ : u (b (f (one r))) - c (one r) = D.ρ (one r) z - z) :
    u (ω.toIntegral.segment (e false) (e true) b) = η.value c := by
  let d : cocycles₁ D := ⟨fun g => u (b (f g)),(mem_cocycles₁_iff _).mpr fun g k => by
    rw [map_mul,(mem_cocycles₁_iff b).mp b.2,map_add,lin]⟩
  have hd : H1π D (d-c) = 0 := by
    apply coboundary_on_generators _ z _ (generate r)
    rintro _ (rfl|rfl|h)
    · exact h₀.symm
    · exact h₁.symm
    · exact h.elim
  obtain ⟨x,hx⟩ := (H1π_eq_zero_iff _).mp hd
  have h := natural b c ⟨x,fun g => (congrFun hx g).symm⟩ false true 1
  rw [map_one] at h
  exact h

variable (S : Sections A r) (b : cocycles₁ A) {f k : Ordered r 4 →* G}
    (sf : (pull A f).ρ.IsSemisimpleRepresentation) (sk : (pull A k).ρ.IsSemisimpleRepresentation)
    {a u v : G}

theorem Sections.exchange (hr : 0 < r) (e : Exchange f k a u v)
    (N : Normalization (pull A f)) (hN : N.period (restrict b f) = (S.form f sf).value (restrict b f)) :
    A.ρ a ((S.form f sf).value (restrict b f)) + (S.form k sk).value (restrict b k) = 0 := by
  let P := projectionOfFrames A b hr e.frames
  let U := P.p.comp (A.ρ a)
  have l : ∀ g x, U (A.ρ (f (turnPair r g)) x) = A.ρ (k g) (U x) := by
    refine by_endpoints (ρ := A.ρ.comp (f.comp (turnPair r))) (τ := A.ρ.comp k) U ?_ ?_
    · intro x
      change U (A.ρ (f (turnPair r (zero r))) x) = A.ρ (k (zero r)) (U x)
      rw [(turnPair_endpoints r).1]
      exact P.linear (zero r) (Or.inl rfl) e.right x
    · intro x
      change U (A.ρ (f (turnPair r (one r))) x) = A.ρ (k (one r)) (U x)
      rw [(turnPair_endpoints r).2]
      exact P.linear (one r) (Or.inr rfl) e.left x
  have h := compare_interval (S.form f sf) (S.form k sk) Bool.not (turnPair r) U
    (restrict b f) (restrict b k) (S.swap _ _ _ _ U l) l (P.z + P.p (b a))
    (by rw [(turnPair_endpoints r).1]; exact P.affine (zero r) (Or.inl rfl) e.right)
    (by rw [(turnPair_endpoints r).2]; exact P.affine (one r) (Or.inr rfl) e.left)
  have sum := congrArg U ((S.form f sf).toIntegral.opposite false true (restrict b f))
  rw [map_add,map_zero] at sum
  change U ((S.form f sf).value (restrict b f)) + U
    ((S.form f sf).toIntegral.segment (!false) (!true) (restrict b f)) = 0 at sum
  rw [h,← hN] at sum
  rw [← hN]
  unfold U at sum
  rwa [LinearMap.comp_apply,P.fixes _ (e.transport A b hr N (Or.inl rfl))
    (e.transport A b hr N (Or.inr rfl))] at sum

end CatLib.Frobenius.Hodge
