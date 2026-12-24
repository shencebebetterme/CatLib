/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:40:39 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Evaluation
public import CatLib.RepresentationTheory.ClassTuples

/-! # The Frobenius count for products of conjugacy classes

The regular-character identity and the class-operator lemma give
the number of solutions with any prescribed product. Keeping the
initial element fixed will also give divisibility of the count.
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

def degree (i : I) : ℂ := i.rep.character 1

omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem degree_ne_zero (i : I) : degree i ≠ 0 := by
  let := irreducible_of_simple i.rep
  exact char_degree_ne_zero (i.rep.ρ : Representation ℂ G i.rep)

theorem regular_sum (x : G) :
    ∑ i : I, degree i * i.rep.character x =
      if x = 1 then (Fintype.card G : ℂ) else 0 := by
  simp only [degree,FDRep.char_one]
  split
  next h =>
    subst x
    have h := character_sum_simples (functions ℂ G) (1 : G)
    have d (i : I) : Module.finrank ℂ (i.rep ⟶ functions ℂ G) = Module.finrank ℂ i.rep :=
      (simple_hom_finrank_swap ℂ _ _).trans (functionsHomEquiv ℂ G i.rep).finrank_eq
    simp only [d,FDRep.char_one] at h
    have f : Module.finrank ℂ (functions ℂ G) = Fintype.card G := by
      change Module.finrank ℂ (G → ℂ) = _
      simp
    simp only [FDRep.char_one]
    exact h.symm.trans (congrArg Nat.cast f)
  next h => exact regular_character_sum h

omit [Fintype (SimpleClass (FDRep ℂ G))] in
theorem class_trace (i : I) (x g : G) :
    ∑ h ∈ members g, i.rep.character (x*h) =
      (members g).card * i.rep.character g / degree i * i.rep.character x := by
  let := irreducible_of_simple i.rep
  exact class_character_sum (i.rep.ρ : Representation ℂ G i.rep) x g

theorem regular_class_sum (x g : G) :
    (members g).card * (∑ i : I, i.rep.character x * i.rep.character g) =
      if x⁻¹ ∈ members g then (Fintype.card G : ℂ) else 0 := by
  calc
    _ = ∑ i : I, degree i * ∑ h ∈ members g, i.rep.character (x*h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [class_trace]
      have d := degree_ne_zero i
      field_simp
    _ = ∑ h ∈ members g, if x⁻¹ = h then (Fintype.card G : ℂ) else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [regular_sum,inv_eq_iff_mul_eq_one]
    _ = _ := Finset.sum_ite_eq _ _ _

theorem completion_formula {n : ℕ} (a : Fin n → G) (x : G) :
    ∑ i : I, degree i * i.rep.character x *
      ∏ j, (members (a j)).card * i.rep.character (a j) / degree i =
      Fintype.card G * ((completions a x).card : ℂ) := by
  induction n generalizing x with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,regular_sum,completions_zero]
    split <;> simp
  | succ n ih =>
    rw [completions_succ,Nat.cast_sum,Finset.mul_sum]
    simp_rw [← ih (fun j => a j.succ)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.prod_univ_succ,← Finset.sum_mul,← Finset.mul_sum,class_trace]
    ring

end CatLib.FiniteGroupRepresentations
