/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:39:08 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightFactor
public import Mathlib.GroupTheory.Index

/-! # A norm calculation with a central commutator pairing

If t permutes a family of elements of B up to character scalar c, it
acts on the pair of products (forward and backward) by c^(2n), where n
is the size of the family. No commutativity of B itself is required.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace InvariantWeight

variable {I : Type*} (w : InvariantWeight G A χ) (bg : B ≤ G)
    {t : E} {c : kˣ} {f g : I → B}

include w bg in
/-- Multiplication of the individual discrepancies in an ordered word. -/
theorem word_factor (l : List I) (h : ∀ i, WeightFactor A χ
    (conj t (f i).val) (g i).val c) :
    WeightFactor A χ (conj t (l.map f).prod.val) (l.map g).prod.val (c ^ l.length) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Subgroup.coe_one, map_one, List.length_nil, pow_zero]
    exact WeightFactor.refl w _
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Subgroup.coe_mul,
      Subgroup.coe_mul, map_mul, List.length_cons, pow_succ']
    exact (h i).mul ih w (bg (g i).property)

include w bg
variable (ab : ⁅B,B⁆ ≤ A)

include ab in
/-- Reindexing contributes two reciprocal scalars. -/
theorem paired_factor [Fintype I] (f : I → B) (e : I ≃ I)
    (step : ∀ i, WeightFactor A χ (conj t (f i).val) (f (e i)).val c) :
    let l := Finset.univ.toList.map f
    ∃ a : kˣ, WeightFactor A χ (conj t l.prod.val) l.prod.val (c ^ Fintype.card I * a) ∧
      WeightFactor A χ (conj t l.reverse.prod.val) l.reverse.prod.val
        (c ^ Fintype.card I * a⁻¹) := by
  classical
  let s := (Finset.univ : Finset I).toList
  have len : s.length = Fintype.card I := Finset.length_toList _
  have perm : (s.map e).Perm s := by
    have nd : s.Nodup := Finset.nodup_toList _
    apply (List.perm_ext_iff_of_nodup (nd.map e.injective) nd).mpr
    intro x
    simp [s, e.surjective x]
  have h : (s.map (f ∘ e)).Perm (s.map f) := by rw [← List.map_map]; exact perm.map f
  obtain ⟨a, ha, hb⟩ := w.perm_factors bg ab h
  have fw := w.word_factor (f := f) (g := f ∘ e) bg s step
  have bw := w.word_factor (f := f) (g := f ∘ e) bg s.reverse step
  rw [len] at fw
  rw [List.map_reverse, List.map_reverse, List.length_reverse, len] at bw
  exact ⟨a, fw.trans ha w, bw.trans hb w⟩

include ab in
/-- For a permutation without scalar change both products are fixed
modulo A. -/
theorem paired_mem [Fintype I] (f : I → B) (e : I ≃ I)
    (step : ∀ i, conj t (f i).val = (f (e i)).val) :
    let l := Finset.univ.toList.map f
    ⁅t,l.prod.val⁆ ∈ A ∧ ⁅t,l.reverse.prod.val⁆ ∈ A := by
  obtain ⟨a, fw, bw⟩ := w.paired_factor (t := t) (c := 1) bg ab f e
    (fun i => by rw [step]; exact WeightFactor.refl w _)
  have hit {y : E} {d : kˣ} (h : WeightFactor A χ (conj t y) y d) : ⁅t,y⁆ ∈ A := by
    obtain ⟨z, hz, _, eq⟩ := h
    change conj t y * y⁻¹ ∈ A
    rwa [eq, mul_inv_cancel_right]
  exact ⟨hit fw, hit bw⟩

include ab in
/-- If both products belong to A, their weights are invariant, so
twice the size of the orbit kills the scalar. -/
theorem paired_power [Fintype I] (f : I → B) (e : I ≃ I)
    (ht : t ∈ G) (step : ∀ i, WeightFactor A χ (conj t (f i).val) (f (e i)).val c)
    (hit : let l := Finset.univ.toList.map f
           l.prod.val ∈ A ∧ l.reverse.prod.val ∈ A) :
    c ^ (Fintype.card I * 2) = 1 := by
  obtain ⟨a, fw, bw⟩ := w.paired_factor bg ab f e step
  have kill {y : E} {d : kˣ} (h : WeightFactor A χ (conj t y) y d) (hy : y ∈ A) :
      d = 1 := mul_right_cancel ((h.val w hy).symm.trans
        ((w.invariant ht hy).trans (one_mul _).symm))
  have eq := congrArg₂ (· * ·) (kill fw hit.1) (kill bw hit.2)
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, one_mul] at eq
  rw [pow_mul, sq, eq]

end InvariantWeight
end CatLib.ProjectiveRep
