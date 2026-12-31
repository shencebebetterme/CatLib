/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:00:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedRotations
public import CatLib.FusionCategory.Frobenius.SheetCriterion

/-! # The two spectral tests for the restriction to a rotation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Primitive
open Spectrum
variable {G : Type} [Group G] {V H : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ G V} {σ : G →* G}
    {U : End ℂ V} {A : (End ℂ H)ˣ} {B : G → H →ₗ[ℂ] V} {g k x y : G}

open Sphere groupCohomology
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [T2Space G]
    {f : FreePair} {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {p : Ordered r 4 →* G}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]

structure Data (κ : ℂ ≃+* PadicAlgCl ℓ) (ρ : Representation ℂ G V)
    (σ : G →* G) (B : G → H →ₗ[ℂ] V) (U : End ℂ V) (A : (End ℂ H)ˣ) : Prop
    extends System ρ σ B U A where
  group : Continuous σ
  cont : PlaceContinuous κ.toRingHom ρ
  cocycle : ∀ h, PlaceContinuous κ.toRingHom (fun z => B z h)

namespace Data
variable (d : Data κ ρ σ B U A)
include d

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem continuous (g : G) : PlaceContinuous κ.toRingHom (shifted ρ B U A g) := by
  apply PlaceContinuous.operator
  intro h
  exact ((d.cocycle h).sub (d.cont.map (LinearMap.applyₗ (origin ρ B U A g h)))).add
    (.const (origin ρ B U A g h))

theorem level (t : Turn σ f g k (p (Four.zero r)) (p (Four.one r)))
    (q : radial (ρ g * U) = 1) : Coordinates.Level κ (forward f) (ρ.comp p) := by
  let ι := evaluate (p (Four.zero r)) (p (Four.one r))
  obtain ⟨L,e⟩ := Pencil.Chart.unit (pure_det q)
  have h : radial L.val = 1 := by rwa [e]
  let z (x : FreePair) := ρ (ι x) - 1
  have c : PlaceContinuous κ.toRingHom z := (d.cont.comp ι.continuous).sub (.const 1)
  have a (x : FreePair) : z (forward f x) = change L.val L (z x) := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := ((End.isUnit_iff _).mp L.isUnit).2 v
    rw [change_spec,e]
    unfold z
    rw [LinearMap.sub_apply,LinearMap.sub_apply,End.one_apply,End.one_apply,map_sub,
      End.mul_apply,End.mul_apply,d.acts (t.action d.group x)]
  intro v
  refine Coordinates.of_matrix (pure.mp (change_pure h h)) c a (LinearMap.applyₗ v) ?_
  intro w
  change (ρ (ι (incl _ w)) - 1) v = ρ (p (Coordinates.loops r w)) v - v
  rw [show ι (incl _ w) = _ from from_loops (p := p) rfl rfl w]
  rfl

theorem off (t : Turn σ f g k (p (Four.zero r)) (p (Four.one r)))
    (q : radial (ρ g * U) = 1) (v : H) :
    Coordinates.Reads κ (forward f) circleᶜ (fun a => shifted ρ B U A g (p a) v) := by
  let ι := evaluate (p (Four.zero r)) (p (Four.one r))
  have e (x : FreePair) : shifted ρ B U A g (ι (forward f x)) =
      change (ρ g * U) A (shifted ρ B U A g (ι x)) :=
    (d.transforms q (t.action d.group x)).symm
  refine Coordinates.of_matrix (change_outside q d.separated)
    ((d.continuous g).comp ι.continuous) e (LinearMap.applyₗ v) ?_
  intro w
  change shifted ρ B U A g (ι (incl _ w)) v = _
  rw [show ι (incl _ w) = _ from from_loops (p := p) rfl rfl w]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
def input (p : Ordered r 4 →* G) (v : H) : cocycles₁ (Rep.of (ρ.comp p)) :=
  ⟨fun a => B (p a) v,(mem_cocycles₁_iff _).mpr fun a b => by rw [map_mul]; exact d.law _ _ _⟩

end Data

end Primitive

end CatLib.Frobenius.Growth
