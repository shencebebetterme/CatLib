/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:24:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteTransport
public import CatLib.FusionCategory.Frobenius.ParallelContraction
public import CatLib.FusionCategory.Frobenius.FiveActive

/-! # Detecting cohomology on a fan of crossing intervals -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge
variable {n a b c d r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r}

open Disk.Cuts TwistQuotient
variable {τ : Representation ℂ (Ordered r n) V} {q : cocycles₁ (Rep.of τ)}
    {v : GroupOf r n → V} {i j : ℕ}

/-- Only pairs of intervals on the cuts 0, i, j, j+1 are used.
At each pair a different primitive is allowed. -/
def FanExact (q : cocycles₁ (Rep.of τ)) : Prop :=
  ∀ i j, 0 < i → i < j → j+1 < n → ∃ x : V,
    τ (meridian r n 0 j) x - x = q (meridian r n 0 j) ∧
    τ (meridian r n i (j+1)) x - x = q (meridian r n i (j+1))

def FanDetection (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∀ q : cocycles₁ (Rep.of τ), FanExact q → H1π _ q = 0

theorem Potential.fan_constant (p : Potential S f τ q v) (s : Coherent (ordered r n) f)
    (z : FanExact q) (hi : 0 < i) (ij : i ≤ j) (jn : j < n) :
    v (split (ordered r n) f 0 i j) = v 1 := by
  induction j,ij using Nat.le_induction with
  | base => rw [split_short (by omega)]
  | succ j ij ih =>
    rcases ij.eq_or_lt with rfl|ij
    · rw [split_short le_rfl]
    have e := Before.one.step s hi ij (show j < n by omega)
    simp only [mul_one] at e
    have k := p.along (Reach.interval s hi ij.le (by omega)) e
    obtain ⟨u,a,b⟩ := z i j hi ij jn
    exact (sub_eq_zero.mp (k.zero u a b)).symm.trans (ih (by omega))

theorem Potential.fan_fixed (p : Potential S f τ q v) (s : Coherent (ordered r n) f)
    (z : FanExact q) (ij : i ≤ j) (jn : j < n) :
    meridian r n i j ∈ fixesNegative q (v 1) := by
  have e : Reach (ordered r n) f (split (ordered r n) f 0 i j) ∧
      v (split (ordered r n) f 0 i j) = v 1 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [s.same jn.le]; exact ⟨.one,rfl⟩
    exact ⟨Reach.interval s hi ij jn.le,p.fan_constant s z hi ij jn⟩
  rw [← e.2]
  exact p.fixed e.1 ij jn.le Fixes.start

theorem Compatible.fan (t : Compatible S f τ) : FanDetection τ := by
  intro q z
  obtain ⟨v,p⟩ := t.lifts q
  have e : orderedMoving (n := n) r 1 (Finset.Icc 1 n) ≤ fixesNegative q (v 1) := by
    rw [orderedMoving,Subgroup.closure_le]
    rintro _ ⟨i,hi,j,hj,ij,rfl⟩
    rw [Finset.mem_Icc] at hi hj
    have k := p.fan_fixed t.coherent z (i := n-j) (j := n-i) (by omega) (by omega)
    rw [meridian,band,show n-(n-i)=i by omega,show n-(n-j)=j by omega] at k
    rwa [reorder_one]
  rw [orderedMoving_top] at e
  exact (H1π_eq_zero_iff q).mpr ⟨v 1,funext fun g => e (Subgroup.mem_top g)⟩

theorem Prepared.fan [FiniteDimensional ℂ V] (t : Prepared κ τ) (a : WeightedOrdered r n)
    (hr : 0 < r) : FanDetection τ := by
  obtain ⟨_,_,h⟩ := t.compatible a hr
  exact h.fan

theorem finite_fan [FiniteDimensional ℂ V] (a : WeightedOrdered r n)
    (hr : 0 < r) (h : (Set.range τ).Finite) : FanDetection τ := by
  obtain ⟨κ⟩ := padic_iso 2
  exact (finite_prepared κ τ h).fan a hr

end Association

end CatLib.Frobenius.Growth
