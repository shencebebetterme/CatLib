/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:37:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ForwardTraceField

/-! # Frobenius classes after extension of the constant field

Keep one representative for each rational point. The only compatibility
needed here is that extension of constants raises its class to the
corresponding power. A sufficiently large extension realizes a prescribed
congruence and meets all the degree thresholds for two fixed tests.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Filter

/-- Finite lists of Frobenius representatives indexed by degree. -/
structure PointClasses (A : Type) [Group A] where
  points : ℕ → Multiset A
  nonempty : ∃ b, 0 < b ∧ ∃ w, w ∈ points b
  extend : ∀ b, 0 < b → ∀ w ∈ points b, ∀ m : ℕ, 0 < m →
    ∃ z ∈ points (b*m), IsConj z (w^m)

namespace PointClasses

variable {A : Type} [Group A] (L : PointClasses A)

/-- All representatives of the classes occurring in positive degrees. -/
def forward : Set A := {x | ∃ b, 0 < b ∧ ∃ w ∈ L.points b, IsConj w x}

theorem inhabited : L.forward.Nonempty := by
  obtain ⟨b,h,w,hw⟩ := L.nonempty
  exact ⟨w,b,h,w,hw,IsConj.refl _⟩

theorem powers (x) (hx : x ∈ L.forward) (m : ℕ) (hm : 0 < m) : x^m ∈ L.forward := by
  obtain ⟨b,hb,w,hw,h⟩ := hx
  obtain ⟨z,hz,k⟩ := L.extend b hb w hw m hm
  exact ⟨_,Nat.mul_pos hb hm,z,hz,k.trans (h.pow m)⟩

/-- The two radii of the point-sum criterion are unused in the
cohomological rigidity criterion. They are supplied as arguments so
the same lists can be used with either criterion. -/
def tests (a b : ℝ) (ha : 0 < a) (hb : a < b) : FrobeniusPoints A where
  forward := L.forward
  powers := L.powers
  points := L.points
  mem n hn x hx := ⟨n,hn,x,hx,IsConj.refl _⟩
  high := b
  middle := a
  pos := ha
  gap := hb

theorem exhaustive {a b : ℝ} {ha : 0 < a} {hb : a < b} :
    (L.tests a b ha hb).Exhaustive := fun _ hx => hx

variable [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]

/-- In any open coset around x, find a power of x represented in
arbitrarily high degree. -/
theorem high (x) (hx : x ∈ L.forward) (N : OpenNormalSubgroup A) (n : ℕ) :
    ∃ d ≥ n, ∃ z ∈ L.points d, ∃ y, IsConj z y ∧ x⁻¹ * y ∈ N := by
  obtain ⟨b,hb,w,hw,h⟩ := hx
  let k := Nat.card (A ⧸ N.toSubgroup)
  have hk : 0 < k := Nat.card_pos
  let m := 1 + k*n
  have hm : 0 < m := by unfold m; omega
  obtain ⟨z,hz,c⟩ := L.extend b hb w hw m hm
  refine ⟨b*m,?_,z,hz,x^m,c.trans (h.pow m),?_⟩
  · exact le_trans ((Nat.le_mul_of_pos_left n hk).trans (Nat.le_add_left _ _))
      (Nat.le_mul_of_pos_left m hb)
  have a : x ^ k ∈ N.toSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  rw [show m = 1 + k*n from rfl,pow_add,pow_one,inv_mul_cancel_left,pow_mul]
  exact N.pow_mem a _

/-- Curves through a fixed point and each sufficiently high degree
point suffice to link arbitrary tests. The threshold may depend on
the fixed point. -/
theorem common {R : A → A → Prop}
    (h : ∀ x ∈ L.forward, ∀ᶠ n : ℕ in atTop, ∀ z ∈ L.points n, ∀ y, IsConj z y → R x y) :
    CommonTests L.forward R := by
  intro x hx y hy N
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((h x hx).and (h y hy))
  obtain ⟨d,hd,z,hz,u,c,k⟩ := L.high x hx N n
  exact ⟨u,k,(hn d hd).1 z hz u c,(hn d hd).2 z hz u c⟩

end PointClasses
end CatLib.Frobenius.External.Companion
