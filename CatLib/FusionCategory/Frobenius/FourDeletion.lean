/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:50:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeActions

/-! # Deleting one of four strands, or forgetting the point at infinity

On four sheets keep track of the position of the deleted strand. On
the fifth sheet the two outer Artin generators have the same image.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open ArtinBraid BraidPadding Three
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev Sheet := Option (Fin 4)

def move (i : Fin 3) (j : Sheet) : GroupOn 3 :=
  match j with
  | none => ![b,a,b] i
  | some k => ![![1,1,b,b],![b,1,1,a],![a,a,1,1]] i k

def act (g : GroupOn 4) := (endpointPerm 4 g).optionCongr

theorem act_mul (g h : GroupOn 4) (j : Sheet) : act (g*h) j = act g (act h j) := by
  cases j <;> rw [act,act,act,map_mul] <;> rfl

theorem act_pure {g : GroupOn 4} (h : endpointPerm 4 g = 1) (j : Sheet) : act g j = j := by
  rw [act,h]
  cases j <;> rfl

def step (i : Fin 3) : Equiv.Perm (Sheet × GroupOn 3) :=
  let p := act (generator 4 i)
  { toFun := fun t => (p t.1,move i t.1 * t.2)
    invFun := fun t => (p.symm t.1,(move i (p.symm t.1))⁻¹ * t.2)
    left_inv := by intro x; simp
    right_inv := by intro x; simp }

theorem pos (i : Fin 3) :
    act (generator 4 i) = (![Equiv.swap 0 1,Equiv.swap 1 2,Equiv.swap 2 3] i :
      Equiv.Perm (Fin 4)).optionCongr := by
  rw [act,endpointPerm,lift_generator]
  fin_cases i <;> rfl

private theorem far : step 0 * step 2 = step 2 * step 0 := by
  apply Equiv.ext
  rintro ⟨_|j,g⟩
  · rfl
  fin_cases j <;>
    simp only [Equiv.Perm.mul_apply,step,Equiv.coe_fn_mk,pos] <;>
    exact Prod.ext rfl (by
      first |
        change 1 * (a * g) = a * (1 * g); simp |
        change b * (1 * g) = 1 * (b * g); simp)

private theorem near (i j : Fin 3) (h : j.val = i.val+1) :
    step i * step j * step i = step j * step i * step j := by
  have cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
  have ab (g : GroupOn 3) : a * (b * (a * g)) = b * (a * (b * g)) := by
    simp only [← mul_assoc,braid]
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply Equiv.ext <;> rintro ⟨_|k,g⟩
  all_goals try fin_cases k
  all_goals
    simp only [Equiv.Perm.mul_apply,step,Equiv.coe_fn_mk,pos]
    refine Prod.ext rfl ?_
    first | exact ab g | exact (ab g).symm |
      (change 1 * (1 * (b * g)) = b * (1 * (1 * g)); simp) |
      (change b * (1 * (1 * g)) = 1 * (1 * (b * g)); simp) |
      (change 1 * (1 * (a * g)) = a * (1 * (1 * g)); simp) |
      (change a * (1 * (1 * g)) = 1 * (1 * (a * g)); simp) | rfl

def sheetAction : GroupOn 4 →* Equiv.Perm (Sheet × GroupOn 3) :=
  ArtinBraid.lift (n := 4) step (fun i j h => by
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 2 := by
      constructor <;> apply Fin.ext
      · change i.val = 0; omega
      change j.val = 2; omega
    exact far) (by exact near)

private theorem run (g : GroupOn 4) (i : Sheet) :
    ∃ x : GroupOn 3, ∀ y, sheetAction g (i,y) = (act g i,x*y) := by
  let K : Subgroup (GroupOn 4) := {
    carrier := {t | ∀ j, ∃ x : GroupOn 3, ∀ y, sheetAction t (j,y) = (act t j,x*y)}
    one_mem' := fun j => ⟨1,fun y => by rw [map_one,one_mul,act_pure (map_one _)]; rfl⟩
    mul_mem' := by
      intro a b ha hb j
      obtain ⟨x,hx⟩ := ha (act b j)
      obtain ⟨z,hz⟩ := hb j
      exact ⟨x*z,fun y => by rw [map_mul,Equiv.Perm.mul_apply,hz,hx,act_mul,mul_assoc]⟩
    inv_mem' := by
      intro a ha j
      obtain ⟨x,hx⟩ := ha (act a⁻¹ j)
      refine ⟨x⁻¹,fun y => ?_⟩
      apply (sheetAction a).injective
      rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,hx,mul_inv_cancel_left,
        ← act_mul,mul_inv_cancel,act_pure (map_one _)]
      rfl }
  have le : ⊤ ≤ K := by
    rw [← show Subgroup.closure (Set.range (generator 4)) = ⊤ by
      rw [generator,PresentedGroup.closure_range_of]]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩ j
    exact ⟨move k j,fun y => by rw [sheetAction,lift_generator]; rfl⟩
  exact le (Subgroup.mem_top g) i

def cut (g : GroupOn 4) (j : Sheet) : GroupOn 3 := (sheetAction g (j,1)).2

theorem action_apply (g : GroupOn 4) (j : Sheet) (y : GroupOn 3) :
    sheetAction g (j,y) = (act g j,cut g j*y) := by
  obtain ⟨x,h⟩ := run g j
  rw [cut,h,h,mul_one]

theorem cut_mul (g h : GroupOn 4) (j : Sheet) :
    cut (g*h) j = cut g (act h j) * cut h j := by
  rw [cut,map_mul,Equiv.Perm.mul_apply,action_apply,action_apply,mul_one]

theorem cut_one (j : Sheet) : cut 1 j = 1 := by rw [cut,map_one]; rfl

theorem cut_gen (i : Fin 3) (j : Sheet) : cut (generator 4 i) j = move i j := by
  rw [cut,sheetAction,lift_generator]
  exact mul_one _

end CatLib.Frobenius.External.Forget
