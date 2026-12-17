/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:00:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReversePeriods
import Mathlib.Tactic.Abel

/-! # Reversal of the period up to a change of affine origin -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open Representation Boundary groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 650000

variable {ι V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (σ : ι → Representation ℂ (Ordered r 4) V)

variable {σ} {P : ι → Module.End ℂ V}

def Joint.normal (h : Joint σ P) (i : ι) : Normalization (Rep.of (σ i)) where
  proj := P i
  kill := h.kill i
  diff := h.diff i
  natural f := h.natural i i f.toLinearMap (fun g x => IntertwiningMap.isIntertwining (σ i) (σ i) f g x)

theorem Normalization.period_fixed {A : Rep.{0} ℂ (Ordered r 4)}
    (N : Normalization A) (b : cocycles₁ A) : N.proj (N.period b) = N.period b := by
  have e := N.kill _ (N.diff (gap A b))
  rw [map_sub,sub_eq_zero] at e
  exact e.symm

variable {A B : Rep.{0} ℂ (Ordered r 4)}

theorem reverse_period (hr : 0 < r)
    (N : Normalization A) (M : Normalization B)
    (b : cocycles₁ A) (d : cocycles₁ B) (u : A →ₗ[ℂ] B)
    (e : ∀ x, M.proj (u x) = u (N.proj x))
    (h₀ : ∀ x, u (A.ρ (zero r) x) = B.ρ (one r) (u x))
    (h₁ : ∀ x, u (A.ρ (one r) x) = B.ρ (zero r) (u x))
    (z : B) (a₀ : u (b (zero r)) - d (one r) = B.ρ (one r) z - z)
    (a₁ : u (b (one r)) - d (zero r) = B.ρ (zero r) z - z) :
    u (N.period b) + M.period d = 0 := by
  obtain ⟨v,w,hv,hw,h⟩ := N.endpoints hr b
  obtain ⟨x,y,hx,hy,k⟩ := M.endpoints hr d
  have zero_fixed : u w - x - z ∈ LinearMap.ker (B.ρ (zero r) - 1) := by
    change B.ρ (zero r) (u w - x - z) - (u w - x - z) = 0
    rw [map_sub,map_sub,← h₁]
    rw [← hw,← hx,map_sub] at a₁
    calc
      _ = (u (A.ρ (one r) w) - u w - (B.ρ (zero r) x - x)) - (B.ρ (zero r) z - z) := by abel
      _ = 0 := sub_eq_zero.mpr a₁
  have one_fixed : u v - y - z ∈ LinearMap.ker (B.ρ (one r) - 1) := by
    change B.ρ (one r) (u v - y - z) - (u v - y - z) = 0
    rw [map_sub,map_sub,← h₀]
    rw [← hv,← hy,map_sub] at a₀
    calc
      _ = (u (A.ρ (zero r) v) - u v - (B.ρ (one r) y - y)) - (B.ρ (one r) z - z) := by abel
      _ = 0 := sub_eq_zero.mpr a₀
  have eq : u (N.period b) + M.period d ∈ ambiguity B := by
    exact Submodule.mem_sup.mpr ⟨_,Submodule.neg_mem _ zero_fixed,_,one_fixed,by
      rw [h,k,map_sub]; abel⟩
  have hh := M.kill _ eq
  rwa [map_add,e,N.period_fixed,M.period_fixed] at hh

theorem exchange_periods {G : Type} [Group G] [Finite ι] (D : Rep.{0} ℂ G)
    [FiniteDimensional ℂ D] (f : ι → Ordered r 4 →* G)
    (ss : ∀ i, (pull D (f i)).ρ.IsSemisimpleRepresentation) :
    ∃ N : ∀ i, Normalization (pull D (f i)),
      ∀ (i j : ι) (u : Module.End ℂ D),
      (∀ x, u (D.ρ (f i (zero r)) x) = D.ρ (f j (one r)) (u x)) →
      (∀ x, u (D.ρ (f i (one r)) x) = D.ρ (f j (zero r)) (u x)) →
      ∀ x, (N j).proj (u x) = u ((N i).proj x) := by
  let R (i : ι) : Representation ℂ (Ordered r 4) D := D.ρ.comp (f i)
  obtain ⟨Q,h⟩ := symmetric_joint R ss
  exact ⟨h.toJoint.normal,h.exchange⟩

end CatLib.Frobenius.Sphere.Four
