/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:21:11 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight

/-! # Class functions on a regular coset orbit

The commutator test is precisely the consistency condition for
extending the value one by conjugation and by a prescribed character.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

variable (w : InvariantWeight G A χ) {x : E} (hx : x ∈ G) (reg : RegularOver G A χ x)

include w reg in
/-- Two descriptions of a conjugate modulo A give the same scalar. -/
theorem RegularOver.weight_eq {a b g h : E} (ha : a ∈ A) (hb : b ∈ A)
    (hg : g ∈ G) (hh : h ∈ G) (e : a * conj g x = b * conj h x) : χ a = χ b := by
  have eq : conj h⁻¹ (a⁻¹ * b) = ⁅h⁻¹ * g, x⁆ := by
    have t : conj g x * (conj h x)⁻¹ = a⁻¹ * b := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← e, inv_mul_cancel_left]
    rw [← t]
    simp [commutatorElement_def, mul_assoc]
  have ab := A.mul_mem (A.inv_mem ha) hb
  have hit := w.conj_mem (G.inv_mem hh) ab
  rw [eq] at hit
  have c := reg _ (G.mul_mem (G.inv_mem hh) hg) hit
  rw [← eq, w.invariant (G.inv_mem hh) ab, w.mul (A.inv_mem ha) hb, w.inv ha,
    inv_mul_eq_one] at c
  exact c

include w hx reg in
/-- Every regular coset supports a class function of the given weight. -/
theorem RegularOver.exists_weightFunction :
    ∃ f : E → k, WeightFunction G A χ f ∧ f x ≠ 0 := by
  classical
  let O (y : E) := ∃ a ∈ A, ∃ g ∈ G, a * conj g x = y
  let f (y : E) := if t : O y then (χ t.choose : k) else 0
  have val (a : E) (ha : a ∈ A) (g : E) (hg : g ∈ G) :
      f (a * conj g x) = χ a := by
    have t : O (a * conj g x) := ⟨a, ha, g, hg, rfl⟩
    dsimp only [f]
    rw [dite_eq_left t]
    obtain ⟨ht, s, hs, eq⟩ := t.choose_spec
    rw [reg.weight_eq w ht ha hs hg eq]
  have mem {y : E} (ne : f y ≠ 0) : O y := by
    by_contra no
    exact ne (dite_eq_right no)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y ne
    obtain ⟨a, ha, g, hg, rfl⟩ := mem ne
    exact G.mul_mem (w.le ha) (G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg))
  · intro a ha y
    by_cases t : O y
    · obtain ⟨b, hb, g, hg, rfl⟩ := t
      rw [val b hb g hg, ← mul_assoc, val _ (A.mul_mem ha hb) g hg, w.mul ha hb, Units.val_mul]
    · have notmem : ¬ O (a*y) := by
        rintro ⟨b, hb, g, hg, e⟩
        exact t ⟨_, A.mul_mem (A.inv_mem ha) hb, g, hg,
          by rw [mul_assoc, e, inv_mul_cancel_left]⟩
      simp [f, t, notmem]
  · intro h hh y
    by_cases t : O y
    · obtain ⟨a, ha, g, hg, rfl⟩ := t
      rw [val _ ha _ hg, map_mul, ← MulAut.mul_apply, ← map_mul,
        val _ (w.conj_mem hh ha) _ (G.mul_mem hh hg), w.invariant hh ha]
    · have notmem : ¬ O (conj h y) := by
        rintro ⟨b, hb, g, hg, e⟩
        apply t
        refine ⟨_, w.conj_mem (G.inv_mem hh) hb, _, G.mul_mem (G.inv_mem hh) hg, ?_⟩
        rw [map_mul (conj : E →* MulAut E), MulAut.mul_apply, ← map_mul, e,
          ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      simp only [f, t, notmem, ↓reduceDIte]
  · have e := val 1 A.one_mem 1 G.one_mem
    simpa using e.trans_ne (χ 1).ne_zero

end CatLib.ProjectiveRep
