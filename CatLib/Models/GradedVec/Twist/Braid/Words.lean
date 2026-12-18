/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:50:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import CatLib.GroupTheory.AssociatorTransgression

/-! # Homogeneous strands with a record of transport -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {G H : Type*} [Group G] [Group H]

abbrev Script (n : ℕ) := FreeGroup (Fin (n-1))
abbrev braid (n : ℕ) : Script n →* GroupOn n := PresentedGroup.mk _
abbrev ends (n : ℕ) := (endpointPerm n).comp (braid n)
abbrev Word (G : Type*) (n : ℕ) := Fin n → G × G

/-- Initial degree, transported along the second coordinate. -/
def degree (a : G × G) := rightConjugation a.2 a.1
def advance (a : G × G) (t : G) : G × G := (a.1, a.2 * t)

def lo (i : Fin (n-1)) : Fin n := ⟨i, by omega⟩
def hi (i : Fin (n-1)) : Fin n := ⟨i.val+1, by omega⟩
def exchange (i : Fin (n-1)) := Equiv.swap (lo i) (hi i)
theorem distinct (i : Fin (n-1)) : lo i ≠ hi i := by simp [lo,hi,Fin.ext_iff]

@[simp] theorem ends_of (i : Fin (n-1)) : ends n (.of i) = exchange i := by
  change endpointPerm n (generator n i) = _
  rw [endpointPerm,lift_generator,AdjacentRelations.transposition,dite_eq_left (by omega)]
  rfl

/-- Crossing from the right. The old left strand picks up the degree of the
old right one. The reverse crossing reads it back from the new left strand. -/
def step (G : Type*) [Group G] (i : Fin (n-1)) : Equiv.Perm (Word G n) where
  toFun w j := if j = lo i then advance (w (hi i)) (degree (w (lo i)))
    else w (exchange i j)
  invFun w j := if j = hi i then advance (w (lo i)) (degree (w (hi i)))⁻¹
    else w (exchange i j)
  left_inv w := by
    funext j
    by_cases hj : j = hi i
    · subst j; simp [advance, exchange, (distinct i).symm]
    · have h : exchange i j ≠ lo i := by
        intro e
        exact hj ((exchange i).injective (e.trans (Equiv.swap_apply_right _ _).symm))
      simp only [hj,h,ite_false]; simp [exchange]
  right_inv w := by
    funext j
    by_cases hj : j = lo i
    · subst j; simp [advance, exchange, distinct i]
    · have h : exchange i j ≠ hi i := by
        intro e
        exact hj ((exchange i).injective (e.trans (Equiv.swap_apply_left _ _).symm))
      simp only [hj,h,ite_false]; simp [exchange]

@[simp] theorem step_apply (i : Fin (n-1)) (w : Word G n) (j : Fin n) :
    step G i w j = if j = lo i then advance (w (hi i)) (degree (w (lo i)))
      else w (exchange i j) := rfl

def run (G : Type*) [Group G] (n : ℕ) : Script n →* Equiv.Perm (Word G n) :=
  FreeGroup.lift (step G)

@[simp] theorem run_of (i : Fin (n-1)) : run G n (.of i) = step G i :=
  FreeGroup.lift_apply_of ..

theorem run_fst (b : Script n) (w : Word G n) (j : Fin n) :
    (run G n b w j).1 = (w ((ends n b)⁻¹ j)).1 := by
  induction b using FreeGroup.induction_on generalizing w j with
  | one => simp
  | of i =>
    simp only [run_of,step_apply,ends_of]
    split
    · subst j; simp [exchange,advance]
    · simp [exchange]
  | inv_of i ih =>
    have e := ih (run G n (FreeGroup.of i)⁻¹ w) (ends n (.of i) j)
    rw [map_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, ← Equiv.Perm.mul_apply, inv_mul_cancel] at e
    rw [map_inv,map_inv,inv_inv]
    exact e.symm
  | mul a b ha hb => simp only [map_mul,Equiv.Perm.mul_apply,ha,hb,mul_inv_rev]

theorem ends_eq_one [Nontrivial G] (b : Script n) (h : run G n b = 1) :
    ends n b = 1 := by
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  apply inv_eq_one.mp
  apply Equiv.ext; intro j
  by_contra hj
  change (ends n b)⁻¹ j ≠ j at hj
  have e := run_fst b (fun k => (if k = j then g else 1, (1 : G))) j
  simp [h,hg] at e
  exact hj e

def project (f : G →* H) (w : Word G n) : Word H n := fun j => (f (w j).1,f (w j).2)

theorem run_project (f : G →* H) (b : Script n) (w : Word G n) :
    run H n b (project f w) = project f (run G n b w) := by
  induction b using FreeGroup.induction_on generalizing w with
  | one => simp
  | of i =>
    funext j
    simp only [run_of, step_apply, project]
    split <;> simp [advance, degree, rightConjugation]
  | inv_of i ih =>
    apply (run H n (.of i)).injective
    rw [map_inv,← Equiv.Perm.mul_apply,mul_inv_cancel,ih,map_inv,← Equiv.Perm.mul_apply,mul_inv_cancel]
    rfl
  | mul a b ha hb => simp only [map_mul,Equiv.Perm.mul_apply,ha,hb]

end CatLib.TwistedBraid
