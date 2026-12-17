/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:09:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.TwoColors

/-! # Counting two-colorings of a diagram

A color is assigned to each node and each wire. The incident colors
must agree. Summing a matrix entry over the two boundaries counts all
assignments, including choices on closed components.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace Colors
universe u
variable {I : Type u}
open Boundary
variable {W X Y Z : Colors}

def mass (f : X ⟶ Y) : ℕ := ∑ x, ∑ y, f x y

theorem mass_pull (f : X → Y) (g : X ⟶ Z) : mass (pull f ≫ g) = mass g := by
  simp only [mass,comp_apply]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z.carrier))
    (t := (Finset.univ : Finset X.carrier))]
  rw [Finset.sum_comm]
  simp [pull]

theorem mass_push (f : X ⟶ Y) (g : Y → Z) : mass (f ≫ push g) = mass f := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [comp_apply]
  rw [Finset.sum_comm]
  simp [push]

theorem mass_tensor (f : W ⟶ X) (g : Y ⟶ Z) :
    mass (f ⊗ₘ g) = mass f * mass g := by
  change (∑ i : W × Y, ∑ j : X × Z, f i.1 j.1 * g i.2 j.2) = _
  simp only [Fintype.sum_prod_type,mass]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mass_move (c : I → Colors) {a b : Boundary I} (e : Move I a b) :
    ∃ i : (a.obj c).carrier ≃ (b.obj c).carrier, (e.iso c).hom = perm i := by
  induction e with
  | refl => exact ⟨Equiv.refl _,rfl⟩
  | assoc => exact ⟨Equiv.prodAssoc _ _ _,rfl⟩
  | left => exact ⟨Equiv.punitProd _,rfl⟩
  | right => exact ⟨Equiv.prodPUnit _,rfl⟩
  | symm e h =>
    obtain ⟨i,t⟩ := h
    refine ⟨i.symm,?_⟩
    change (e.iso c).inv = perm i.symm
    apply (cancel_epi (e.iso c).hom).mp
    rw [Iso.hom_inv_id,t,perm_trans]
    funext x y
    simp only [perm,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  | trans e f h k =>
    obtain ⟨i,t⟩ := h
    obtain ⟨j,u⟩ := k
    exact ⟨i.trans j,by rw [Move.iso,Iso.trans_hom,t,u,perm_trans]⟩
  | pair e f h k =>
    obtain ⟨i,t⟩ := h
    obtain ⟨j,u⟩ := k
    exact ⟨i.prodCongr j,by rw [Move.iso,tensorIso_hom,t,u,tensor_perm]⟩

variable (c : I → Counter)
local notation "P" => Functor.obj paint ∘ c

def mono : (a : Boundary I) → two → (a.obj (P)).carrier
  | empty, _ => ()
  | wire _, i => i
  | pair x y, i => (mono x i,mono y i)

theorem join_pull (a : Boundary I) :
    a.join c paint = pull (mono c a) := by
  induction a with
  | empty => rfl
  | wire => exact (pull_id two).symm
  | pair x y h k =>
    change (x.join c paint ⊗ₘ y.join c paint) ≫ pull diag = _
    rw [h,k,tensor_pull,pull_pull]
    rfl

theorem split_push (a : Boundary I) :
    a.split c paint = push (mono c a) := by
  induction a with
  | empty | wire => rfl
  | pair x y h k =>
    change push diag ≫ (x.split c paint ⊗ₘ y.split c paint) = _
    rw [h,k,tensor_push,push_push]
    rfl

theorem mass_conjugate {a b : Boundary I} (f : a.obj c ⟶ b.obj c) :
    mass (conjugate c paint f) = 2 := by
  rw [conjugate,join_pull,split_push,paint_map,mass_pull,mass_push]
  rw [← push_id]
  simp [mass,push]
  rfl

end Colors
end CatLib.StringDiagram
