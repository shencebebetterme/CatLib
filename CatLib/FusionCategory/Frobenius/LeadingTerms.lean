/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:32:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlternatingRoots
public import CatLib.FusionCategory.Frobenius.RankinMoments

/-! # Leading roots of a signed sum of spectra

Retain the specified multiset, allowing positive and negative
corrections below a strict radius. A second sum bounded by a smaller
radius can be subtracted without altering the leading roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {R S : ℝ} {X Y Z : Multiset ℂ} {f g : ℕ+ → ℂ}

def SmallerRoots (R : ℝ) (X : Multiset ℂ) : Prop :=
  0 ∉ X ∧ ∀ z ∈ X, ‖z‖ < R

theorem SmallerRoots.empty (R) : SmallerRoots R 0 := by
  simp [SmallerRoots]

theorem SmallerRoots.add (x : SmallerRoots R X) (y : SmallerRoots R Y) : SmallerRoots R (X+Y) :=
  ⟨fun m => (Multiset.mem_add.mp m).elim x.1 y.1,
    fun a m => (Multiset.mem_add.mp m).elim (x.2 a) (y.2 a)⟩

theorem SmallerRoots.mono (x : SmallerRoots R X) (h : R ≤ S) : SmallerRoots S X :=
  ⟨x.1,fun a ha => (x.2 a ha).trans_le h⟩

theorem SmallerRoots.erase (x : SmallerRoots R X) :
    X.filter (fun z => R ≤ ‖z‖) = 0 :=
  Multiset.filter_eq_nil.mpr fun z hz => (x.2 z hz).not_ge

/-- An exact expansion up to multisets of strictly smaller roots. -/
structure LeadingTerms (R : ℝ) (X : Multiset ℂ) (f : ℕ+ → ℂ) : Prop where
  nonzero : 0 ∉ X
  bound : ∀ z ∈ X, ‖z‖ ≤ R
  terms : ∃ P N, SmallerRoots R P ∧ SmallerRoots R N ∧
    ∀ n : ℕ+, f n = powerSum X n + powerSum P n - powerSum N n

theorem LeadingTerms.single (nz : 0 ∉ X) (h : ∀ z ∈ X, ‖z‖ ≤ R)
    (e : ∀ n : ℕ+, f n = powerSum X n) : LeadingTerms R X f :=
  ⟨nz,h,0,0,.empty R,.empty R,by simpa [powerSum] using e⟩

theorem LeadingTerms.alternating (nz : 0 ∉ X) (h : ∀ z ∈ X, ‖z‖ ≤ R)
    (y : SmallerRoots R Y)
    (e : ∀ n : ℕ+, f n = powerSum X n - powerSum Y n) : LeadingTerms R X f :=
  ⟨nz,h,0,Y,.empty R,y,by simpa [powerSum] using e⟩

theorem LeadingTerms.sub (h : LeadingTerms R X f) (k : LeadingTerms S Y g)
    (lt : S < R) : LeadingTerms R X (f-g) := by
  obtain ⟨P,N,hp,hn,e⟩ := h.terms
  obtain ⟨A,B,ha,hb,d⟩ := k.terms
  have y : SmallerRoots R Y := ⟨k.nonzero,fun z hz => lt_of_le_of_lt (k.bound z hz) lt⟩
  refine ⟨h.nonzero,h.bound,P+B,N+Y+A,hp.add (hb.mono lt.le),
    (hn.add y).add (ha.mono lt.le),fun n => ?_⟩
  rw [Pi.sub_apply,e,d]
  simp only [powerSum,Multiset.map_add,Multiset.sum_add]
  abel

theorem LeadingTerms.compare (h : LeadingTerms R X f) (k : LeadingTerms R Y f) :
    X.filter (fun z => R ≤ ‖z‖) = Y.filter (fun z => R ≤ ‖z‖) := by
  obtain ⟨P,N,hp,hn,e⟩ := h.terms
  obtain ⟨A,B,ha,hb,d⟩ := k.terms
  have u : X+P+B = Y+A+N := by
    apply multiset_of_powers
    · simp [h.nonzero,hp.1,hb.1]
    · simp [k.nonzero,ha.1,hn.1]
    intro n pos
    have a := (e ⟨n,pos⟩).symm.trans (d ⟨n,pos⟩)
    simp only [powerSum] at a
    simp only [Multiset.map_add,Multiset.sum_add]
    exact sub_eq_sub_iff_add_eq_add.mp a
  simpa only [Multiset.filter_add,hp.erase,hn.erase,ha.erase,hb.erase,add_zero] using
    congrArg (Multiset.filter fun z : ℂ => R ≤ ‖z‖) u

end CatLib.Frobenius.External.Companion
