/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:36:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConjugateGauss
public import CatLib.FusionCategory.Frobenius.TraceFrames

/-! # Lifting component indicators to a root chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

variable {m : ℕ} (pos : 0 < m)
    (c : ∀ a : k, algebraMap k N a ∈ invariants ρ)
    (fix : ∀ j, z j ^ m ∈ invariants ρ)
    (t : Tests V z (ρ.comp (keeps ρ z).subtype) D b W)

include pos c fix t

theorem Tests.conjugate_bounded : D ≤ bounded ρ W := by
  obtain ⟨u,e,p⟩ := t.chart.unit
  apply p.contains
  · rintro _ ⟨a,rfl⟩
    exact bounded_iff.mpr fun g => by
      change ρ g (atVars V z a) ∈ W
      rw [act_vars c]
      exact (t.gauss.conjugate pos fix g).integral _
  refine bounded_iff.mpr fun g => ?_
  have r := t.gauss.conjugate pos fix g
  have v : W.valuation (atVars V (ρ g ∘ z) b) = 1 :=
    ((W.valuation_le_one_iff _).mpr (r.integral b)).eq_of_not_lt fun h =>
      t.unit.not_lt ((t.gauss.small _).mpr ((r.small _).mp h))
  change u.val = atVars V z b at e
  rw [← W.valuation_le_one_iff,Units.val_inv_eq_inv_val,map_inv₀,map_inv₀,e,act_vars c,v,inv_one]

theorem Tests.all_bounded : integralRing D ≤ bounded ρ W := by
  intro r h
  refine bounded_iff.mpr fun g => ?_
  let U := W.comap (ρ g).toRingHom
  have sub : D ≤ U.toSubring := fun _ d =>
    bounded_iff.mp (t.conjugate_bounded pos c fix d) g
  exact int_le sub h

variable [Finite G] [Infinite k] [Infinite (ResidueField V)]

theorem Tests.lift_indicator (v : Indicator ρ W x) :
    ∃ d ∈ integralRing D, ∀ g, W.valuation (ρ g (x-d)) < 1 := by
  let H := keeps ρ z
  let _ := Fintype.ofFinite H
  let τ := ρ.comp H.subtype
  obtain ⟨I,i,a,r,h⟩ := dual (int_stable t.fixed) t.free
  let y (j) := orbitSum τ ((r j).val*x)
  choose d hd u using fun j => t.trace_residue (v.restrict H) (r j).2
  have l (j g) : W.valuation (ρ g (y j - d j)) < 1 :=
    t.gauss.propagate pos c fix g ((t.over.fixed _).mp
      ((invariants τ).sub_mem (sum_fixed _ _) (t.fixed (hd j)))) (u j)
  refine ⟨∑ j, (a j).val * d j,(integralRing D).sum_mem fun j _ =>
    (integralRing D).mul_mem (a j).2 (base_int (hd j)),fun g => ?_⟩
  have e : x - ∑ j, (a j).val * d j = ∑ j, (a j).val * (y j - d j) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,sub_left_inj]
    exact (h x).symm
  rw [e,map_sum]
  apply W.valuation.map_sum_lt one_ne_zero
  intro j _
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).mpr
    (bounded_iff.mp (t.all_bounded pos c fix (a j).2) g))).trans_lt (l j g)

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
