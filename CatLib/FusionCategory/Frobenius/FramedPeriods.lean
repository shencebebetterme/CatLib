/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:03:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameProjection
public import CatLib.FusionCategory.Frobenius.PairFactor

/-! # Period antisymmetry for a reversal up to turns of the four disks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open Representation Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (D : Rep.{0} ℂ G)
    (b : cocycles₁ D) {u v : G}

variable {f k : Ordered r 4 →* G} {a : G}

/-- The same exchange of ends is allowed to carry two different framing corrections. -/
structure Exchange (f k : Ordered r 4 →* G) (a : G) (u v : G) : Prop where
  frames : Frames k u v
  left : a * f (zero r) = k (one r) * v * a
  right : a * f (one r) = k (zero r) * u * a

theorem Exchange.central (e : Exchange f k a u v) {z : G} (hz : z = u ∨ z = v) :
    ∀ g, Commute (a⁻¹ * z * a) (f g) := by
  have h (g) : Commute z (k g) := by
    rcases hz with rfl|rfl
    · exact (e.frames.fst _).symm
    · exact (e.frames.snd _).symm
  have hu : Commute z u := by
    rcases hz with rfl|rfl
    · exact Commute.refl _
    · exact e.frames.commute.symm
  have hv : Commute z v := by
    rcases hz with rfl|rfl
    · exact e.frames.commute
    · exact Commute.refl _
  have aux {x y : G} (ex : a * x = y * a) (hy : Commute z y) : Commute (a⁻¹ * z * a) x := by
    show a⁻¹ * z * a * x = x * (a⁻¹ * z * a)
    have eq : a * (a⁻¹ * z * a) = z * a := by group
    apply mul_left_cancel (a := a)
    rw [← mul_assoc,eq,mul_assoc,ex,← mul_assoc a x,ex,mul_assoc y,eq,
      ← mul_assoc,hy.eq,mul_assoc]
  exact commute_all _ (aux e.left ((h _).mul_right hv)) (aux e.right ((h _).mul_right hu))

theorem Exchange.transport (e : Exchange f k a u v) (hr : 0 < r)
    (N : Normalization (pull D f)) {z : G} (hz : z = u ∨ z = v) :
    D.ρ z (D.ρ a (N.period (restrict b f))) = D.ρ a (N.period (restrict b f)) := by
  have h := N.centralizer f hr b _ (e.central hz)
  have hh := congrArg (D.ρ a) h
  rw [← Module.End.mul_apply,← map_mul,show a * (a⁻¹ * z * a) = z * a by group,
    map_mul,Module.End.mul_apply] at hh
  exact hh

/-- A simultaneous choice of periods anti-invariant for every such change
of coordinates, including the corrections from all disk frames. -/
theorem framed_periods {ι : Type} [Finite ι] [FiniteDimensional ℂ D] (hr : 0 < r)
    (p : ι → Ordered r 4 →* G) (ss : ∀ i, (pull D (p i)).ρ.IsSemisimpleRepresentation) :
    ∃ N : ∀ i, Normalization (pull D (p i)),
    ∀ (i j : ι) (a u v : G), Exchange (p i) (p j) a u v → ∀ b : cocycles₁ D,
      D.ρ a ((N i).period (restrict b (p i))) + (N j).period (restrict b (p j)) = 0 := by
  obtain ⟨N,hN⟩ := exchange_periods D p ss
  refine ⟨N,?_⟩
  intro i j a u v e b
  let P := projectionOfFrames D b hr e.frames
  have l := P.linear (one r) (Or.inr rfl) e.left
  have k := P.linear (zero r) (Or.inl rfl) e.right
  have h := reverse_period hr (N i) (N j) (restrict b (p i)) (restrict b (p j))
    (P.p.comp (D.ρ a)) (hN i j _ l k) l k _
    (P.affine (one r) (Or.inr rfl) e.left) (P.affine (zero r) (Or.inl rfl) e.right)
  rwa [LinearMap.comp_apply,P.fixes _ (e.transport D b hr _ (Or.inl rfl))
    (e.transport D b hr _ (Or.inr rfl))] at h

end CatLib.Frobenius.Sphere.Four
