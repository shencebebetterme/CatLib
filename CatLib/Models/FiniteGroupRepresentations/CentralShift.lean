/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:42:39 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ClassProducts

/-! # Central shifts in the finite-group product formula

A singleton class represented by an element squaring to one acts
by a sign on each irreducible. The product formula with these signed
degrees differs by the corresponding central shift of the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {G : Type} [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]
local notation "R" => FDRep ℂ G
local notation "I" => SimpleClass (FDRep ℂ G)
local notation "K" => GrothendieckRing (FDRep ℂ G)

open FiniteGroupCharacter

variable {z : G} (single : members z = {z}) (sqz : z*z = 1)

def ratio (z : G) (i : I) : ℂ := i.rep.character z / degree i

omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem char_shift (single : members z = {z}) (x : G) (i : I) :
    i.rep.character (x*z) = ratio z i * i.rep.character x := by
  have h := class_trace i x z
  simpa only [single,Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,ratio] using h

omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem char_shift_power (single : members z = {z}) (x : G) (i : I) (n : ℕ) :
    i.rep.character (x*z^n) = ratio z i ^ n * i.rep.character x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,char_shift single,ih,pow_succ']
    exact (mul_assoc ..).symm

include single sqz
omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem ratio_sq (i : I) : ratio z i ^ 2 = 1 := by
  have e := char_shift_power single 1 i 2
  rw [one_mul,sq z,sqz] at e
  exact mul_right_cancel₀ (degree_ne_zero i) (e.symm.trans (one_mul _).symm)

omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem degree_over_shift (i : I) :
    (i.rep.character z)⁻¹ = ratio z i / degree i := by
  have d := degree_ne_zero i
  have e := ratio_sq single sqz i
  have v : i.rep.character z = ratio z i * degree i :=
    (div_mul_cancel₀ _ d).symm
  rw [v,mul_inv,show (ratio z i)⁻¹ = ratio z i from inv_eq_of_mul_eq_one_left (by rw [← sq,e]),
    div_eq_mul_inv]

omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem product_shift {n : ℕ} (a : Fin n → G) (i : I) :
    (∏ j, (members (a j)).card * i.rep.character (a j) / i.rep.character z) =
      ratio z i ^ n * (∏ j, (members (a j)).card * i.rep.character (a j) / degree i) := by
  have e (j : Fin n) : (members (a j)).card * i.rep.character (a j) / i.rep.character z =
      ratio z i * ((members (a j)).card * i.rep.character (a j) / degree i) := by
    rw [div_eq_mul_inv,degree_over_shift single sqz i]
    ring
  simp only [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem fixed_count {n : ℕ} (x y : G) (a : Fin n → G) :
    ∑ i : I, i.rep.character x * i.rep.character y *
      (∏ j, (members (a j)).card * i.rep.character (a j) / i.rep.character z) * (members y).card =
    Fintype.card G * ((completions (Fin.cons y a) (x*z^n)).card : ℂ) := by
  rw [← completion_formula]
  apply Finset.sum_congr rfl
  intro i _
  rw [product_shift single sqz,char_shift_power single,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have d := degree_ne_zero i
  field_simp

theorem tuple_count {n : ℕ} (x y : G) (a : Fin n → G) :
    ∑ i : I, i.rep.character x * i.rep.character y *
      (∏ j, (members (a j)).card * i.rep.character (a j) / i.rep.character z) *
        ((members x).card * (members y).card : ℂ) =
    Fintype.card G * ((completions (Fin.cons x (Fin.cons y a)) (z^n)).card : ℂ) := by
  rw [← completion_formula]
  apply Finset.sum_congr rfl
  intro i _
  have h := char_shift_power single 1 i n
  rw [one_mul] at h
  rw [product_shift single sqz,h,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change _ = degree i * (ratio z i ^ n * degree i) * _
  have d := degree_ne_zero i
  field_simp

end CatLib.FiniteGroupRepresentations
