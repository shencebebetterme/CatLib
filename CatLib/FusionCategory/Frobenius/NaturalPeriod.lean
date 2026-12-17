/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:12:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommutantProjection
public import CatLib.FusionCategory.Frobenius.FourPeriods
public import CatLib.FusionCategory.Frobenius.FixedLift

/-! # A linear four-point period compatible with intertwiners

Splitting the endpoint ambiguity over the commutant gives a
representative on the original fiber, depending only on the class.
The splitting is a choice. This construction does not impose the
five-point pentagon relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open groupCohomology Boundary TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {r : ℕ} (A : Rep.{0} ℂ (Ordered r 4))


open Representation Constituent

/-- A choice of representatives of the interval quotient. -/
structure Normalization where
  proj : Module.End ℂ A
  kill : ∀ v ∈ ambiguity A, proj v = 0
  diff : ∀ v, v - proj v ∈ ambiguity A
  natural : ∀ f : IntertwiningMap A.ρ A.ρ, ∀ v, proj (f v) = f (proj v)

theorem normalization [FiniteDimensional ℂ A] (ss : A.ρ.IsSemisimpleRepresentation) :
    Nonempty (Normalization A) := by
  have stable (f : IntertwiningMap A.ρ A.ρ) (g : Ordered r 4) (v : A)
      (hv : v ∈ LinearMap.ker (A.ρ g - 1)) : f v ∈ LinearMap.ker (A.ρ g - 1) := by
    have h : A.ρ g v = v := sub_eq_zero.mp hv
    change A.ρ g (f v) - f v = 0
    rw [← f.isIntertwining,h,sub_self]
  have h (f : IntertwiningMap A.ρ A.ρ) (v : A) (hv : v ∈ ambiguity A) :
      f v ∈ ambiguity A := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨_,stable f _ x hx,_,stable f _ y hy,(map_add f _ _).symm⟩
  obtain ⟨p,hp,hd,he⟩ := project_commutant ss (ambiguity A) h
  exact ⟨⟨p,hp,hd,he⟩⟩

namespace Normalization

variable {A} (N : Normalization A)

def period : cocycles₁ A →ₗ[ℂ] A := N.proj.comp (gap A)

theorem period_criterion (hr : 0 < r) (b : cocycles₁ A) :
    N.period b = 0 ↔ H1π A b = 0 := by
  rw [gap_criterion A hr]
  refine ⟨fun h => ?_,N.kill _⟩
  have hd := N.diff (gap A b)
  rwa [show N.proj (gap A b) = 0 from h,sub_zero] at hd

theorem period_eq (hr : 0 < r) {b c : cocycles₁ A} (h : H1π A b = H1π A c) :
    N.period b = N.period c := by
  rw [← sub_eq_zero,← map_sub,N.period_criterion hr,map_sub,sub_eq_zero]
  exact h

theorem period_natural {b c : cocycles₁ A} (f : IntertwiningMap A.ρ A.ρ)
    (h : ∀ g, f (b g) = c g) : f (N.period b) = N.period c := by
  have h' (g : Ordered r 4) : f (primitive b r g) = primitive c r g :=
    primitive_natural b c f.toLinearMap (MonoidHom.id _) h _ _
  change f (N.proj (gap A b)) = N.proj (gap A c)
  rw [← N.natural,gap_eq,gap_eq,map_sub,h',h']

/-- Every flat map to a constant line kills the chosen period. -/
theorem constant (ss : A.ρ.IsSemisimpleRepresentation) (ℓ : A →ₗ[ℂ] ℂ)
    (fixed : ∀ g v, ℓ (A.ρ g v) = ℓ v) (b : cocycles₁ A) : ℓ (N.period b) = 0 := by
  by_contra nz
  let K : Subrepresentation A.ρ := {
    toSubmodule := LinearMap.ker ℓ
    apply_mem_toSubmodule := fun g v hv => (fixed g v).trans hv }
  obtain ⟨v,hv,hfix⟩ := fixedLift_of_semisimple ss K (N.period b) fun g =>
    show ℓ (_ - _) = 0 by rw [map_sub,fixed,sub_self]
  have ne : v ≠ 0 := by
    intro h
    have he : ℓ (v - N.period b) = 0 := hv
    rw [map_sub,h,map_zero,zero_sub,neg_eq_zero] at he
    exact nz he
  let f := (ℓ.smulRight v).intertwiningMap_of_isIntertwiningMap A.ρ A.ρ
    (fun g x => by rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,fixed,map_smul,hfix])
  have h (x : A) : A.ρ (zero r) (f x) = f x := by
    change A.ρ (zero r) (ℓ x • v) = ℓ x • v
    rw [map_smul,hfix]
  have mem : f (gap A b) ∈ ambiguity A :=
    Submodule.mem_sup_left (show f (gap A b) ∈ LinearMap.ker (A.ρ (zero r) - 1) from
      sub_eq_zero.mpr (h _))
  have he : ℓ (N.period b) • v = 0 :=
    (N.natural f (gap A b)).symm.trans (N.kill _ mem)
  exact smul_ne_zero nz ne he

/-- The period is a difference of endpoint primitives. The two
primitives can be altered independently in their fixed spaces. -/
theorem endpoints (hr : 0 < r) (b : cocycles₁ A) :
    ∃ z w : A, A.ρ (zero r) z - z = b (zero r) ∧ A.ρ (one r) w - w = b (one r) ∧
      N.period b = z - w := by
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (N.diff (gap A b))
  have hx' : A.ρ (zero r) x = x := sub_eq_zero.mp hx
  have hy' : A.ρ (one r) y = y := sub_eq_zero.mp hy
  refine ⟨primitive b r (zero r) - x,primitive b r (one r) + y,?_,?_,?_⟩
  · rw [map_sub,hx',sub_sub_sub_cancel_right]
    exact primitive_eq b hr (pair_period r _)
  · rw [map_add,hy',add_sub_add_right_eq_sub]
    exact primitive_eq b hr (pair_period r _)
  · change x + y = gap A b - N.period b at he
    rw [gap_eq] at he
    calc
      _ = primitive b r (zero r) - primitive b r (one r) - (x+y) := by
        rw [he,sub_sub_cancel]
      _ = _ := by abel

/-- Commuting motions preserve the actual representative, even though
the restricted cocycle itself need only be preserved up to coboundary. -/
theorem transport (hr : 0 < r) (b : cocycles₁ A) (u : IntertwiningMap A.ρ A.ρ)
    (z : A) (h : ∀ g, u (b g) - b g = A.ρ g z - z) : u (N.period b) = N.period b := by
  let c : cocycles₁ A := ⟨fun g => u (b g),(mem_cocycles₁_iff _).mpr fun g k => by
    rw [(mem_cocycles₁_iff b).mp b.2,map_add,u.isIntertwining]⟩
  refine (N.period_natural (b := b) (c := c) u (fun _ => rfl)).trans (N.period_eq hr ?_)
  rw [← sub_eq_zero,← map_sub]
  exact (H1π_eq_zero_iff _).mpr ⟨z,funext fun g => (h g).symm⟩

variable {G : Type} [Group G] {B : Rep.{0} ℂ G} (f : Ordered r 4 →* G)

/-- Applies to the motions inside any one of the attached disks. -/
theorem centralizer (n : Normalization (pull B f)) (hr : 0 < r) (b : cocycles₁ B)
    (a : G) (h : ∀ g, Commute a (f g)) :
    B.ρ a (n.period (restrict b f)) = n.period (restrict b f) := by
  have eq (g x) : B.ρ a (B.ρ (f g) x) = B.ρ (f g) (B.ρ a x) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,(h g).eq]
  let u := (B.ρ a).intertwiningMap_of_isIntertwiningMap (pull B f).ρ (pull B f).ρ eq
  refine n.transport hr (restrict b f) u (b a) ?_
  intro g
  have ht := congrArg (fun t => b t) (h g).eq
  rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at ht
  change B.ρ a (b (f g)) - b (f g) = B.ρ (f g) (b a) - b a
  calc
    _ = (B.ρ a (b (f g)) + b a) - b (f g) - b a := by abel
    _ = _ := by rw [ht,add_sub_cancel_right]

end Normalization

end CatLib.Frobenius.Sphere.Four
