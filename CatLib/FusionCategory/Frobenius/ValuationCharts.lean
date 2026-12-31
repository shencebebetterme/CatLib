/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:27:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConnectedReduction

/-! # Integral charts for a Gauss valuation

A chart used for the trace argument has to lift binary functions on
the components and control denominators. The charts may be chosen
separately for each test valuation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
    {D : Subring N} {u r x : N}


structure IntegralChart (V : ValuationSubring k) (W : ValuationSubring N)
    (ρ : G →* RingAut N) (z : J → N) (D : Subring N) (u : N) : Prop where
  fixed : D ≤ invariants ρ
  scalars : ∀ a, scalar V N a ∈ D
  below : D ≤ W.toSubring
  denom : u ∈ D
  unit : W.valuation u = 1
  coords : ∀ j, z j * u ∈ D
  divide : ∀ y ∈ invariants ρ, y ∈ integralRing D →
    ∀ c : k, y / algebraMap k N c ∈ W → y / algebraMap k N c ∈ integralRing D
  lift : ∀ {b : G → N} {x}, Binary b → Near ρ W b x 1 →
    ∃ v ∈ integralRing D, Near ρ W b v 1

/-- Normalized charts after adjoining roots. -/
theorem chart_of_roots [Finite G] [Infinite k] [Infinite (ResidueField V)]
    {I : Type} {y : I → N} {p : MvPolynomial I V} {E : Subring N} {m : ℕ}
    (pos : 0 < m) (c : ∀ a, algebraMap k N a ∈ invariants ρ)
    (fix : ∀ i, y i ^ m ∈ invariants ρ)
    (t : Tests V y (ρ.comp (keeps ρ y).subtype) E p W)
    (base : D ≤ E) (larger : E ≤ integralRing D)
    (f : D ≤ invariants ρ) (sc : ∀ a, scalar V N a ∈ D)
    (mem : u ∈ D) (un : W.valuation u = 1) (b : ∀ j, z j * u ∈ D) :
    IntegralChart V W ρ z D u := by
  have e := Arrangement.Diagonal.same_integral base larger
  refine ⟨f,sc,base.trans t.below,mem,un,b,?_,?_⟩
  · intro a h l v q
    rw [← e] at l ⊢
    have aE : a ∈ E := by
      rw [← t.invariants_eq]
      exact ⟨l,fun g => h g.val⟩
    exact base_int (saturated t.chart t.gauss t.below aE q)
  intro b x v q
  obtain ⟨d,h,a⟩ := t.lift_indicator pos c fix (q.indicator v)
  rw [e] at h
  exact ⟨d,h,q.move (by simpa only [map_one] using a)⟩

structure Covered (V : ValuationSubring k) (W : ValuationSubring N)
    (ρ : G →* RingAut N) (z : J → N) : Prop where
  gal : Over ρ (fixedField k z)
  ind : AlgebraicIndependent k z
  gauss : Gauss V W z
  vertical : Distinct ρ W
  charts : ∀ U : ValuationSubring N, (∀ a, scalar V N a ∈ U) →
    ∀ r : N, 1 ≤ U.valuation r → (∀ i, U.valuation (z i) ≤ U.valuation r) →
      ∃ D u, IntegralChart V W ρ z D u ∧ D ≤ U.toSubring ∧ 1 ≤ U.valuation u * U.valuation r

namespace Covered

variable (C : Covered V W ρ z)
include C

theorem bounded_section {b : N} (h : b ∈ integralRing (poly (scalar V N) z)) :
    b ∈ bounded ρ W := by
  have f (j) : z j ∈ invariants ρ := (C.gal.fixed _).mpr
    (IntermediateField.subset_adjoin _ _ (mem_range_self j))
  have le : poly (scalar V N) z ≤ invariants ρ :=
    poly_le (fun a => C.gal.constants a.val) f
  exact bounded_iff.mpr fun g => int_le (poly_le C.gauss.spec C.gauss.vars)
    (int_stable le g _ h)

variable [Fintype G] {v : G → N} {b : N}

theorem local_sum (h : b ∈ integralRing (poly (scalar V N) z))
    (cof : Cofinal W) (bin : Binary v) (start : Near ρ W v x 1)
    (n : r ≠ 0) {d : ℕ}
    (po : ∀ (D : Subring N) (u : N), u ∈ D → (∀ a, scalar V N a ∈ D) →
      (∀ j, z j * u ∈ D) → u ^ d * b ∈ integralRing D)
    (c : IntegralChart V W ρ z D u) :
    ∃ y ∈ invariants ρ, y ∈ W ∧ u ^ d * y ∈ integralRing D ∧
      W.valuation ((∑ g, ρ g b * v g) - y) < W.valuation r := by
  obtain ⟨t,e,a⟩ := c.lift bin start
  obtain ⟨w,m,near⟩ := Near.lift bin cof a e r n
  have bs := C.bounded_section h
  refine ⟨orbitSum ρ (b*w),sum_fixed _ _,?_,?_,?_⟩
  · exact sum_bounded (Subring.mul_mem _ bs
      (bounded_iff.mpr fun g => int_le c.below (int_stable c.fixed g _ m)))
  · rw [← sum_scale ((invariants ρ).pow_mem (c.fixed c.denom) d),← mul_assoc]
    exact Subring.sum_mem _ fun g _ => int_stable c.fixed g _
      (Subring.mul_mem _ (po D u c.denom c.scalars c.coords) m)
  have nr := (zero_le.trans_lt (near 1)).ne'
  rw [Valuation.map_sub_swap,orbitSum,← Finset.sum_sub_distrib]
  apply W.valuation.map_sum_lt nr
  intro g _
  rw [map_mul (ρ g),← mul_sub,map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).mpr
    (bounded_iff.mp bs g))).trans_lt (near g)

end Covered

end CatLib.Frobenius.External.Companion.Specialization.Mixed
