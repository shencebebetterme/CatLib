/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:34:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReducedParameters

/-! # Dual systems for the field trace on integral subrings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing
variable {N G : Type} [Field N] [Group G] {ρ : G →* RingAut N}
    {W : ValuationSubring N} {D S : Subring N} {x r : N}

section
variable [Fintype G]

def orbitSum (ρ : G →* RingAut N) (x : N) := ∑ g, ρ g x

theorem sum_fixed (ρ : G →* RingAut N) (x : N) : orbitSum ρ x ∈ invariants ρ := by
  intro g
  rw [orbitSum,map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by
    rw [← RingAut.mul_apply,← map_mul]; rfl

theorem sum_scale (h : r ∈ invariants ρ) : orbitSum ρ (r*x) = r*orbitSum ρ x := by
  rw [orbitSum,orbitSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_mul,h g]

theorem sum_bounded (u : x ∈ bounded ρ W) : orbitSum ρ x ∈ W :=
  W.toSubring.sum_mem fun g _ => bounded_iff.mp u g

theorem dual (e : Stable ρ S) (f : UnramifiedAt ρ S) :
    ∃ (I : Type) (_ : Fintype I) (a b : I → S), ∀ x : N,
      ∑ i, (a i).val * orbitSum ρ ((b i).val*x) = x := by
  let _ := MulSemiringAction.compHom S e.action
  obtain ⟨I,u,a,b,c⟩ := FreeAction.delta (f.free e)
  refine ⟨I,u,a,b,fun x => ?_⟩
  have d (g : G) : ∑ i, (a i).val * ρ g (b i).val = if g = 1 then 1 else 0 := by
    have h := congrArg S.subtype (c g)
    rw [map_sum,apply_ite S.subtype,map_one,map_zero] at h
    exact h
  simp only [orbitSum,Finset.mul_sum,map_mul,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,d]
  simp

end

/-- The conjugates reduce to the characteristic function of a set of components. -/
def Indicator (ρ : G →* RingAut N) (W : ValuationSubring N) (x : N) : Prop :=
  ∀ g, W.valuation (ρ g x) < 1 ∨ W.valuation (ρ g x - 1) < 1

theorem Indicator.mem (v : Indicator ρ W x) : x ∈ bounded ρ W := by
  refine bounded_iff.mpr fun g => ?_
  rcases v g with s | s
  · exact (W.valuation_le_one_iff _).mp s.le
  have m := W.toSubring.add_mem ((W.valuation_le_one_iff _).mp s.le) W.one_mem
  rwa [sub_add_cancel] at m

theorem Indicator.restrict (v : Indicator ρ W x) (H : Subgroup G) :
    Indicator (ρ.comp H.subtype) W x := fun g => v g.val

variable [Fintype G]

theorem Indicator.partial_sum (v : Indicator ρ W x) (st : Stable ρ S)
    (le : S ≤ W.toSubring) (m : r ∈ S) :
    ∃ b ∈ S, W.valuation (orbitSum ρ (r*x) - b) < 1 := by
  have e (g) : ∃ b ∈ S, W.valuation (ρ g (r*x) - b) < 1 := by
    have h := st g r m
    have a := (W.valuation_le_one_iff _).mpr (le h)
    rcases v g with t | t
    · refine ⟨0,S.zero_mem,?_⟩
      rw [sub_zero,map_mul,map_mul]
      exact (mul_le_of_le_one_left zero_le a).trans_lt t
    refine ⟨_,h,?_⟩
    rw [map_mul,← mul_sub_one,map_mul]
    exact (mul_le_of_le_one_left zero_le a).trans_lt t
  choose b hb u using e
  refine ⟨∑ g, b g,S.sum_mem (fun i _ => hb i),?_⟩
  rw [orbitSum,← Finset.sum_sub_distrib]
  exact W.valuation.map_sum_lt one_ne_zero fun i _ => u i

variable {k J : Type} [Field k] [Algebra k N] {z : J → N} {V : ValuationSubring k}
    {b : MvPolynomial J V}

theorem Tests.trace_residue (t : Tests V z ρ D b W) (v : Indicator ρ W x) (m : r ∈ integralRing D) :
    ∃ d ∈ D, W.valuation (orbitSum ρ (r*x) - d) < 1 := by
  obtain ⟨u,h,e⟩ := v.partial_sum (int_stable t.fixed) (int_le t.below) m
  exact approximate t.gauss t.chart t.below ((t.over.fixed _).mp (sum_fixed _ _))
    (sum_bounded ((bounded ρ W).mul_mem (t.int_le_bounded m) v.mem)) h e

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
