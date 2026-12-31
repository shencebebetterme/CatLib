/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:32:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurveSamples
public import CatLib.FusionCategory.Frobenius.TraceNeighborhood

/-! # Descending a trace congruence through a finite quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {Q G K : Type} [Group Q] [Group G] [MetricSpace K] [IsUltrametricDist K]
    {u : Q → Set K} {δ : ℝ} {q : G →* Q} {f : G → K}

theorem close_trans {a b c : K} (h : dist a b ≤ δ) (e : dist b c ≤ δ) :
    dist a c ≤ δ :=
  (IsUltrametricDist.dist_triangle_max a b c).trans (max_le h e)

/-- The possible trace values on each conjugacy class have diameter
bounded by the requested precision. -/
structure ClassValues (u : Q → Set K) (δ : ℝ) : Prop where
  total : ∀ x, (u x).Nonempty
  stable : ∀ {x y}, IsConj x y → u x ⊆ u y
  bound : ∀ x, ∀ a ∈ u x, ∀ b ∈ u x, dist a b ≤ δ

namespace ClassValues

variable (v : ClassValues u δ)

/-- The full subgroup of translations preserving all trace residues. -/
def kernel (v : ClassValues u δ) : Subgroup Q where
  carrier := {x | ∀ y, ∀ a ∈ u (x*y), ∀ b ∈ u y, dist a b ≤ δ}
  one_mem' := by intro y; rw [one_mul]; exact v.bound y
  mul_mem' := by
    intro x y hx hy z a ha b hb
    rw [mul_assoc] at ha
    obtain ⟨c,hc⟩ := v.total (y*z)
    exact close_trans (hx _ _ ha _ hc) (hy _ _ hc _ hb)
  inv_mem' := by
    intro x hx z a ha b hb
    rw [dist_comm]
    exact hx _ _ (by rw [mul_inv_cancel_left]; exact hb) _ ha

instance : v.kernel.Normal := by
  constructor
  intro x hx g y a ha b hb
  have l : IsConj (g*x*g⁻¹*y) (x*(g⁻¹*y*g)) := by
    apply isConj_iff.mpr
    exact ⟨g⁻¹,by simp [mul_assoc]⟩
  exact hx _ _ (v.stable l ha) _
    (v.stable (isConj_iff.mpr ⟨g⁻¹,by simp⟩) hb)

def Agrees (u : Q → Set K) (δ : ℝ) (q : G →* Q) (f : G → K) : Prop :=
  ∀ g, ∀ a ∈ u (q g), dist (f g) a ≤ δ

include v in
omit [IsUltrametricDist K] in
theorem agrees_dense [TopologicalSpace G] [TopologicalSpace Q] [DiscreteTopology Q]
    (c : Continuous q) (k : Continuous f)
    (d : Dense {g | f g ∈ u (q g)}) : Agrees u δ q f := by
  intro g a ha
  have op := (isOpen_discrete ({q g} : Set Q)).preimage c
  refine closure_minimal ?_ (isClosed_le (k.dist continuous_const) continuous_const)
    (op.inter_closure ⟨show q g ∈ ({q g} : Set Q) from rfl,d g⟩)
  intro h m
  have eq : q h = q g := m.1
  exact v.bound _ _ m.2 _ (eq.symm ▸ ha)

theorem belongs (v : ClassValues u δ) (onto : Surjective q) (e : Agrees u δ q f)
    {x : G} (h : ∀ y, f (x*y) = f y) : q x ∈ v.kernel := by
  intro y a ha b hb
  obtain ⟨z,rfl⟩ := onto y
  rw [← map_mul] at ha
  have m := e _ a ha
  rw [h,dist_comm] at m
  exact close_trans m (e _ _ hb)

theorem near (e : Agrees u δ q f) {x : G} (h : q x ∈ v.kernel) : dist (f x) (f 1) ≤ δ := by
  obtain ⟨a,ha⟩ := v.total (q x)
  obtain ⟨b,hb⟩ := v.total (q 1)
  have m := e _ b hb
  rw [dist_comm] at m
  exact close_trans (e _ _ ha) (close_trans (h _ _ (by rw [map_one,mul_one]; exact ha) _ hb) m)

end ClassValues

end CatLib.Frobenius.External.Companion.Affine.Jets
