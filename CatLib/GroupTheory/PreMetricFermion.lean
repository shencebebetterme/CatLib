/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:24:44 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricForm
public import CatLib.GroupTheory.AbelianTraceCyclic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Splitting off the transparent odd element in a pre-metric group

In the group calculation of EGNO 9.15.4(ii), the odd element is not a
square. Its nonzero image modulo doubles can therefore be detected by
a linear functional with values in the two-element field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle

variable {k G : Type*} [Field k] [CommGroup G] [Finite G]

/-- A radical element with nontrivial quadratic value is not a square. -/
theorem PreMetricForm.not_square_of_radical {Q : PreMetricForm k G} {u : G}
    (nontrivial : Q.q u ≠ 1) (rad : ∀ a, polarization Q.q u a = 1) :
    ¬ ∃ a : G, a ^ 2 = u := by
  rintro ⟨a, rfl⟩
  let q : quadraticForms G kˣ := ⟨Q.q, Q.inv, Q.polar_mul⟩
  have hp : bilinear q (a ^ 2) a = 1 := rad a
  rw [map_pow, MonoidHom.pow_apply, bilinear_self] at hp
  apply nontrivial
  change q.val (a ^ 2) = 1
  rw [quadratic_pow]
  simpa only [← pow_two, ← pow_mul] using hp

/-- A nonzero class modulo doubles has a character taking value one on it. -/
theorem exists_parity_character {A : Type*} [AddCommGroup A] {v : A}
    (odd : ¬ ∃ a : A, 2 • a = v) : ∃ d : A →+ ZMod 2, d v = 1 := by
  let H := (nsmulAddMonoidHom (α := A) 2).range
  let := QuotientAddGroup.zmodModule (n := 2) (H := H) (fun a => ⟨a,rfl⟩)
  let p := QuotientAddGroup.mk' H
  have hv : p v ≠ 0 := by
    intro h
    exact odd ((QuotientAddGroup.eq_zero_iff v).mp h)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hv
  refine ⟨l.toAddMonoidHom.comp p, ?_⟩
  change l (p v) = 1
  have cases : ∀ n : ZMod 2, n = 0 ∨ n = 1 := by decide
  exact (cases _).resolve_left hl

/-- A parity character detecting a specified element of order two splits off
that element as a direct factor. -/
theorem parity_direct_factor {A : Type*} [AddCommGroup A] {v : A} (ord : v + v = 0)
    (d : A →+ ZMod 2) (odd : d v = 1) :
    ∃ e : ZMod 2 × d.ker ≃+ A, e (1,0) = v := by
  have cases : ∀ n : ZMod 2, n = 0 ∨ n = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  let s : ZMod 2 →+ A := {
    toFun := fun n => if n = 0 then 0 else v
    map_zero' := by simp
    map_add' := by
      intro a b
      rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;> simp [ord, two] }
  have sect (n : ZMod 2) : d (s n) = n := by
    rcases cases n with rfl | rfl <;> simp [s, odd]
  let e : ZMod 2 × d.ker ≃+ A := {
    toFun := fun p => s p.1 + p.2.val
    invFun := fun a => (d a, ⟨a - s (d a), by simp [AddMonoidHom.mem_ker, sect]⟩)
    left_inv := by
      rintro ⟨i,h⟩
      have zero : d h.val = 0 := h.property
      apply Prod.ext
      · simp [sect,zero]
      · apply Subtype.ext
        change s i + h.val - s (d (s i + h.val)) = h.val
        rw [map_add, sect, zero, add_zero]
        abel
    right_inv := by intro a; dsimp; abel
    map_add' := by rintro ⟨i,x⟩ ⟨j,y⟩; change s (i+j) + (x.val+y.val) = _; rw [map_add]; abel }
  exact ⟨e, by change s 1 + 0 = v; simp [s]⟩

end CatLib
