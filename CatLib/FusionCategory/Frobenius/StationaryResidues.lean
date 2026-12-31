/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:18:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HorizontalConstants

/-! # Separating a horizontal point from the rest of its orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


def stationary (ρ : G →* RingAut N) (U : ValuationSubring N) (g : G) : Prop :=
  ∀ z ∈ bounded ρ U, U.valuation (ρ g z - z) < 1

variable [Finite G] {g : G}

omit [Finite G] in
theorem stationary.one (ρ : G →* RingAut N) (U : ValuationSubring N) :
    stationary ρ U 1 := by simp [stationary]

theorem stationary.mem (s : stationary ρ U g) (a : ManyUnits ρ U) (x : N) :
    ρ g x ∈ U ↔ x ∈ U := by
  have st (z) (m : z ∈ U) : ρ g z ∈ U := by
    have l := a.full s m
    exact (U.valuation_le_one_iff _).mp (by
      simpa using (U.valuation.map_add _ _).trans
        (max_le l.le ((U.valuation_le_one_iff _).mpr m)))
  refine ⟨fun h => ?_,st x⟩
  have iter (j : ℕ) : ρ (g^(j+1)) x ∈ U := by
    induction j with
    | zero => simpa using h
    | succ j ih => rw [pow_succ',map_mul,RingAut.mul_apply]; exact st _ ih
  simpa only [Nat.sub_add_cancel (Nat.card_pos (α := G)),pow_card_eq_one',map_one,
    RingAut.one_apply] using iter (Nat.card G-1)

theorem stationary.lead (s : stationary ρ U g) (a : ManyUnits ρ U)
    (c : ∀ d : k, algebraMap k N d ∈ invariants ρ) (pos : 0 < m) (pow : g^m = 1)
    (ne : x ≠ 0) : ∃ b : U, residue U b = 1 ∧ b.val * x^m = ρ g (x^m) := by
  let f : G →* Gal(N/k) :=
    { toFun u := AlgEquiv.ofRingEquiv (f := ρ u) (fun d => c d u)
      map_one' := AlgEquiv.ext fun z => show ρ 1 z = z by rw [map_one]; rfl
      map_mul' u v := AlgEquiv.ext fun z => show ρ (u*v) z = ρ u (ρ v z) by rw [map_mul]; rfl }
  let t : Axis.stabilizing k U := ⟨f g,s.mem a,fun _ h => a.full s h⟩
  exact Axis.leading_power t pos (show (f g ^ m) x = x by rw [← map_pow,pow,map_one]; rfl) ne

variable [IsAlgClosed k] (gal : Over ρ (fixedField k (pt t))) (h : constants k U)
    (small : U.valuation t < 1)

include gal h small

theorem separate (e : ¬stationary ρ U g) :
    ∃ a ∈ bounded ρ U, U.valuation a = 1 ∧ U.valuation (ρ g a) < 1 := by
  unfold stationary at e
  push Not at e
  obtain ⟨a,b,u⟩ := e
  have m := bounded_stable g _ b
  obtain ⟨c,r⟩ := h.bounded_residue small gal m (bounded_le m)
  let d := algebraMap k N c
  have fix : d ∈ invariants ρ := gal.constants c
  have md : d ∈ bounded ρ U := bounded_iff.mpr fun i => by rw [fix i]; exact h c
  have n := (bounded ρ U).sub_mem b md
  have l : U.valuation (ρ g a - d) < 1 :=
    (U.valuation_lt_one_iff ((⟨_,bounded_le m⟩ : U) - ⟨_,h c⟩)).mp
      ((residue_eq_zero_iff _).mp (by rw [map_sub]; exact sub_eq_zero.mpr r.symm))
  refine ⟨_,n,le_antisymm ((U.valuation_le_one_iff _).mpr (bounded_le n)) ?_,
    by rw [map_sub,fix g]; exact l⟩
  by_contra! w
  have v := (U.valuation.map_add _ _).trans_lt (max_lt l (by rwa [Valuation.map_neg] :
    U.valuation (-(a-d)) < 1))
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right] at v
  exact u.not_gt v

theorem separator :
    ∃ a ∈ bounded ρ U, U.valuation a = 1 ∧ ∀ g, ¬stationary ρ U g → U.valuation (ρ g a) < 1 := by
  let _ := Fintype.ofFinite G
  have f (s : Finset G) : ∃ a ∈ bounded ρ U, U.valuation a = 1 ∧
      ∀ g ∈ s, ¬stationary ρ U g → U.valuation (ρ g a) < 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_mem _,by simp⟩
    | @insert g s _ ih =>
      obtain ⟨a,b,r,k⟩ := ih
      by_cases e : stationary ρ U g
      · exact ⟨a,b,r,fun i m v => k i ((Finset.mem_insert.mp m).resolve_left
          (fun eq => v (eq.symm ▸ e))) v⟩
      obtain ⟨z,t,w,l⟩ := separate gal h small e
      refine ⟨z*a,mul_mem t b,by rw [map_mul,w,r,one_mul],fun i m v => ?_⟩
      rw [map_mul,map_mul]
      rcases Finset.mem_insert.mp m with rfl|q
      · exact (mul_le_of_le_one_right zero_le
          ((U.valuation_le_one_iff _).mpr (bounded_iff.mp b _))).trans_lt l
      exact (mul_le_of_le_one_left zero_le
        ((U.valuation_le_one_iff _).mpr (bounded_iff.mp t _))).trans_lt (k _ q v)
  simpa using f Finset.univ

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
