/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:30:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PencilPolynomial

/-! # Lifting the exceptional fibres and choosing a rational basepoint. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Filter Function Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {n : ℕ}


open Polynomial
namespace Cover
variable (H : Cover n) (K : Type) [Field K] [CharZero K]

def deleted : Set K := {x | (extPoly K H.poly).eval x = 0 ∨ (extPoly K H.poly).eval x = 1}

abbrev marksIn : H.deleted K ↪ K := Embedding.subtype (· ∈ H.deleted K)

theorem degree (x : K) : (extPoly K H.poly - C x).natDegree = H.poly.natDegree := by
  rw [natDegree_sub_C,extPoly,natDegree_map]

theorem nonzero : extPoly K H.poly ≠ 0 := by
  have h := H.pos
  rw [← natDegree_map (algebraMap ℚ K)] at h
  exact ne_of_apply_ne natDegree (by simpa using h.ne')

theorem ne_const (x : K) : extPoly K H.poly - C x ≠ 0 := by
  apply ne_of_apply_ne natDegree
  rw [H.degree,natDegree_zero]
  exact H.pos.ne'

theorem finite (x : K) : {z : K | (extPoly K H.poly).eval z = x}.Finite :=
  (finite_setOfPred_isRoot (H.ne_const K x)).subset fun _ e => by
    simpa [IsRoot.def,sub_eq_zero] using e

theorem finite_deleted : (H.deleted K).Finite := (H.finite K 0).union (H.finite K 1)

instance : Finite (H.deleted K) := (H.finite_deleted K).to_subtype

variable [IsAlgClosed K]

theorem onto (x : K) : ∃ z : K, (extPoly K H.poly).eval z = x := by
  have d : 0 < (extPoly K H.poly - C x).natDegree := H.degree K x ▸ H.pos
  obtain ⟨z,h⟩ := IsAlgClosed.exists_root _
    (natDegree_pos_iff_degree_pos.mp d).ne'
  exact ⟨z,by simpa [IsRoot.def,sub_eq_zero] using h⟩

instance : Nontrivial (H.deleted K) := by
  obtain ⟨x,hx⟩ := H.onto K 0
  obtain ⟨y,hy⟩ := H.onto K 1
  exact ⟨⟨⟨x,Or.inl hx⟩,⟨y,Or.inr hy⟩,fun e =>
    zero_ne_one (hx.symm.trans ((congrArg (fun z : H.deleted K =>
      (extPoly K H.poly).eval z.val) e).trans hy))⟩⟩

variable {K}

theorem in_range (j : K →+* ℂ) (z : ℂ) (h : z ∈ H.deleted ℂ) : z ∈ j.range := by
  have a (t : K) (e : (extPoly ℂ H.poly).eval z = j t) : z ∈ j.range :=
    (IsAlgClosed.splits _).mem_range_of_isRoot (H.ne_const K t) (by
      rw [IsRoot.def,Polynomial.map_sub,rat_map,map_C,eval_sub,eval_C,e,sub_self])
  rcases h with h|h
  · exact a 0 (by simpa using h)
  exact a 1 (by simpa using h)

theorem image (j : K →+* ℂ) :
    range (fun x : H.deleted K => j x.val) = H.deleted ℂ := by
  ext z
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    change (extPoly ℂ H.poly).eval (j x) = 0 ∨ (extPoly ℂ H.poly).eval (j x) = 1
    rw [rat_eval]
    rcases hx with a|b <;> simp_all
  intro h
  obtain ⟨x,rfl⟩ := H.in_range j z h
  change (extPoly ℂ H.poly).eval (j x) = 0 ∨ (extPoly ℂ H.poly).eval (j x) = 1 at h
  rw [rat_eval, map_eq_zero_iff _ j.injective, map_eq_one_iff _ j.injective] at h
  exact ⟨⟨x,h⟩,rfl⟩

theorem cuts (u : Pair n) : (extPoly ℂ H.poly).eval (collision (start n) u) = 1 := by
  rw [← rational,extPoly,eval_map]
  change eval₂ _ (algebraMap ℚ ℂ (value u)) _ = 1
  rw [eval₂_at_apply,H.marks,map_one]

theorem basepoint : ∃ z : ℚ, (z : ℂ) ∉ H.deleted ℂ := by
  exact Set.Finite.exists_notMem ((H.finite_deleted ℂ).preimage
    (Rat.cast_injective (α := ℂ)).injOn)

theorem regular (x : ℂ) (h : x ≠ 0) (k : x ≠ 1) :
    (extPoly ℂ H.poly - C x).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  simp only [coe_aeval_eq_eval,eval_C,map_sub,derivative_C,sub_zero]
  by_cases e : (derivative (extPoly ℂ H.poly)).eval z = 0
  · have b := H.branch z e
    exact Or.inl (sub_ne_zero.mpr (by rintro rfl; exact b.elim h k))
  exact Or.inr e

end Cover

end CatLib.Frobenius.Pencil
