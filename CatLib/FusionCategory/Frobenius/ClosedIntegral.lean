/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:42:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodExtension

/-! # Closed representatives in path coordinates

Choose reference paths to a collection of points in a contractible
chamber. An arrow is then given by a source, a target and a loop.
The identity loop between different points runs in the chamber.
We use inverse parallel transport and traversal order.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open groupCohomology Boundary Sphere Representation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (A : Rep.{0} ℂ G)

structure Integral (V : Type) where
  path : V → V → G → (cocycles₁ A →ₗ[ℂ] A)
  compose : ∀ i j k g h b, path i k (g*h) b =
    A.ρ g (path j k h b) + path i j g b
  represents : ∀ i b, ∃ v : A, ∀ g, path i i g b = b g - (A.ρ g v - v)
  exact_zero : ∀ b, H1π A b = 0 → ∀ i j g, path i j g b = 0

namespace Integral
variable {A} {V : Type} (ω : Integral A V)

def segment (i j : V) := ω.path i j 1

theorem add (i j k : V) (b : cocycles₁ A) :
    ω.segment i j b + ω.segment j k b = ω.segment i k b := by
  simpa only [segment,mul_one,map_one,Module.End.one_apply,add_comm] using
    (ω.compose i j k 1 1 b).symm

theorem potential (o i j : V) (b : cocycles₁ A) :
    ω.segment i j b = ω.segment o j b - ω.segment o i b :=
  eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (ω.add _ _ _ _))

theorem opposite (i j : V) (b : cocycles₁ A) :
    ω.segment i j b + ω.segment j i b = 0 := by
  rw [ω.add,ω.potential i i i,sub_self]

theorem loop_relation (i j : V) (g : G) (b : cocycles₁ A) :
    A.ρ g (ω.segment i j b) + ω.path i i g b =
      ω.path j j g b + ω.segment i j b := by
  have h := ω.compose i i j g 1 b
  have e := ω.compose i j j 1 g b
  rw [mul_one] at h
  rw [one_mul,map_one,Module.End.one_apply] at e
  exact h.symm.trans e

end Integral

variable {A}

/-- Naturality for a map of local systems, allowing a map of spaces
and a change of lift of the cohomology class. -/
def Preserves {H : Type} [Group H] {B : Rep.{0} ℂ H} {U V : Type}
    (ω : Integral A U) (η : Integral B V) (e : V → U) (f : H →* G)
    (u : A →ₗ[ℂ] B) : Prop :=
  ∀ (b : cocycles₁ A) (c : cocycles₁ B), (∃ z : B, ∀ g, u (b (f g)) - c g = B.ρ g z - z) →
    ∀ i j g, u (ω.path (e i) (e j) (f g) b) = η.path i j g c

/-- Inertia loops are stationary in their local charts. -/
structure Interval (B : Rep.{0} ℂ (Ordered r 4)) extends Integral B Bool where
  start : ∀ b, path false false (Four.zero r) b = 0
  finish : ∀ b, path true true (Four.one r) b = 0

namespace Interval
variable {B : Rep.{0} ℂ (Ordered r 4)} (ω : Interval B)

abbrev value := ω.toIntegral.segment false true

theorem primitives (b : cocycles₁ B) :
    ∃ x y : B, B.ρ (Four.zero r) x - x = b (Four.zero r) ∧
      B.ρ (Four.one r) y - y = b (Four.one r) ∧ ω.value b = x-y := by
  obtain ⟨v,hv⟩ := ω.represents false b
  refine ⟨v,v-ω.value b,?_,?_,(sub_sub_cancel _ _).symm⟩
  · exact (sub_eq_zero.mp ((hv _).symm.trans (ω.start b))).symm
  · have h := ω.toIntegral.loop_relation false true (Four.one r) b
    rw [hv,ω.finish,zero_add] at h
    change B.ρ _ (v-ω.toIntegral.segment false true b) - _ = _
    rw [map_sub]
    calc
      _ = (B.ρ (Four.one r) v - v) - B.ρ (Four.one r) (ω.value b) + ω.value b := by abel
      _ = _ := by unfold value; rw [eq_sub_iff_add_eq.mpr h]; abel

end Interval
end CatLib.Frobenius.Hodge
