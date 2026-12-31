/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:34:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedConjugates

/-! # Reading a coordinate projection along a ramification-controlled curve -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

variable {j : J} {r : Fin p} {t : E} {V : ValuationSubring E} {m : ℕ} {W : Subring E}

theorem powered [Fact p.Prime] [CharP E p] {v : J → E}
    {u : (J → Fin p) → E} (hu : ∀ i, u i ∈ W)
    (other : ∀ i ∈ U, ∃ d : W, v i = d.val^p) :
    ∃ d : W, part v u S U = d.val^p := by
  have h (b : J → Fin p) : ∃ c : W, (∏ i ∈ U, v i ^ (b i : Fin p).val) = c.val^p := by
    choose! d e using other
    refine ⟨∏ i ∈ U, d i ^ (b i).val,?_⟩
    change _ = W.subtype _ ^ p
    rw [_root_.map_prod,← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [map_pow,e i hi,← pow_mul,← pow_mul,mul_comm p]
    rfl
  choose c eq using h
  refine ⟨∑ b ∈ S, c b * (⟨u b,hu b⟩ : W),?_⟩
  change _ = W.subtype _ ^ p
  rw [map_sum,sum_pow_char]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eq,map_mul,mul_pow]
  rfl

structure Probe (p : ℕ) (z : J → K) (D : Subring K) (j : J) (H : Set K)
    (f : PartialMap K E) (V : ValuationSubring E) (W : Subring E) (t : E) (m : ℕ) : Prop where
  parameter : Parameter V t
  cop : p.Coprime m
  le : D ≤ f.dom
  regular : ∀ d ∈ D, f.val d ∈ V
  defined : ∀ a ∈ H, a ∈ f.dom ∧ f.val a ∈ W
  grid : ∀ a : W, Value V t m a.val
  main : ∃ c : W, c.val ∈ V ∧ f.val (z j) = t + c.val^p
  other : ∀ i, i ≠ j → ∃ d : W, f.val (z i) = d.val^p

namespace Probe

variable {H : Set K} {f : PartialMap K E} (q : Probe p z D j H f V W t m)

include q

theorem scale_mem : scale t m p ∈ V := by
  unfold scale
  split
  · exact V.one_mem
  exact V.pow_mem q.parameter.mem _

theorem bound [Fact p.Prime] [CharP E p] (mz : ∀ j, z j ∈ D) (ma : ∀ i, a i ∈ H)
    (int : IsIntegral D (part z a S U)) (hj : j ∈ U) (r : Fin p) :
    part z a (select S j r) (U.erase j) ∈ f.dom ∧
      scale t m p * f.val (part z a (select S j r) (U.erase j)) ∈ V := by
  have map (A B) := f.on_part (S := A) (U := B) (fun i => q.le (mz i))
    (fun i => (q.defined _ (ma i)).1)
  refine ⟨(map _ _).1,?_⟩
  rw [(map _ _).2]
  have reg := f.integral q.le q.regular (map S U).1 int
  rw [(map S U).2,part_sum hj] at reg
  have u (i : Fin p) : ∃ d : W, part (f.val ∘ z) (f.val ∘ a)
      (select S j i) (U.erase j) = d.val^p :=
    powered (fun i => (q.defined _ (ma i)).2) fun i hi => q.other i (Finset.mem_erase.mp hi).1
  choose d hd using u
  obtain ⟨c,mc,ec⟩ := q.main
  simp_rw [hd,Function.comp_apply,ec] at reg
  rw [hd]
  exact q.parameter.coefficients q.cop W.subtype q.grid d c mc reg r

end Probe

end Axis

end CatLib.Frobenius.External.Companion.Specialization
