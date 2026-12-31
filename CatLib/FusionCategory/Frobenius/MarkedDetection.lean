/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:13:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedPentagon

/-! # Detection via propagation of the boundary primitive -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open TwistQuotient Sphere Boundary groupCohomology ArtinBraid ColoredBraid Disk
variable {n a b c d i j r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {I : Type} {J : Type*} {w : Fin n → J}

variable {τ : Representation ℂ (Colored r w) V} {S : Hodge.FourForms V r}
    {x : GroupOn n} {q : cocycles₁ (Rep.of τ)} {v : GroupOf r n → V}

theorem Potential.constant (p : Potential S f (τ.comp (Cuts.chartMap r w x))
    (restrict q (Cuts.chartMap r w x)) v) (s : Coherent (ordered r n) f)
    (z : Cuts.Pairs q) (hi : 0 < i) (ij : i ≤ j) (jn : j < n) :
    v (split (ordered r n) f 0 i j) = v 1 := by
  induction j,ij using Nat.le_induction with
  | base => rw [split_short (by omega)]
  | succ j ij ih =>
    rcases ij.eq_or_lt with rfl|ij
    · rw [split_short le_rfl]
    have e := Before.one.step s hi ij (show j < n by omega)
    simp only [mul_one] at e
    have k := p.marked (q := q) (Reach.interval s hi ij.le (by omega)) e
    obtain ⟨u,a,b⟩ := z x (n-(j+1)) (n-j) (n-i) n
      (by omega) (by omega) (by omega) (by omega) le_rfl
    exact (sub_eq_zero.mp (k.zero u b a)).symm.trans (ih (by omega))

theorem Potential.primitive (p : Potential S f (τ.comp (Cuts.chartMap r w x))
    (restrict q (Cuts.chartMap r w x)) v) (s : Coherent (ordered r n) f)
    (z : Cuts.Pairs q) (ij : i ≤ j) (jn : j < n) :
    Cuts.loop r w x (n-j) (n-i) ∈ fixesNegative q (v 1) := by
  have e : Reach (ordered r n) f (split (ordered r n) f 0 i j) ∧
      v (split (ordered r n) f 0 i j) = v 1 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [s.same jn.le]; exact ⟨.one,rfl⟩
    exact ⟨Reach.interval s hi ij jn.le,p.constant s z hi ij jn⟩
  rw [← e.2]
  exact p.fixed e.1 ij jn.le Fixes.start

/-- With a compatible ordered system, four-point detection holds at all
levels and lengths. Restriction to the colored group uses a finite quotient. -/
theorem Compatible.detect (t : Compatible S f (τ.comp (Cuts.chartMap r w 1)))
    (q : cocycles₁ (Rep.of τ)) (z : Cuts.Pairs q) : H1π (Rep.of τ) q = 0 := by
  obtain ⟨v,p⟩ := t.lifts (restrict q (Cuts.chartMap r w 1))
  have e : Cuts.moving r w 1 (Finset.Icc 1 n) ≤ fixesNegative q (v 1) := by
    rw [Cuts.moving_le]
    intro i hi j hj ij
    rw [Finset.mem_Icc] at hi hj
    have k := p.primitive (q := q) t.coherent z (i := n-j) (j := n-i) (by omega) (by omega)
    rwa [show n-(n-i)=i by omega,show n-(n-j)=j by omega] at k
  exact Cuts.root_vanishing q ⟨v 1,fun a => e a.property⟩

end Association

end CatLib.Frobenius.Growth
