/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:20:27 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Radical
public import CatLib.Models.WZW.OddOrthogonal.Ising
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Infinite rank of the order-two super-Witt factor -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem orderTwo_exponent (x : orderTwo) : 2 • x = 0 := by
  apply Subtype.ext
  change (2:ℕ) • (x.val : SuperWittGroup ℂ) = 0
  obtain ⟨x,h⟩ := x
  change (2:ℕ) • x = 0
  unfold orderTwo at h
  induction h using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨Y,_,_,o,rfl⟩ := hy
    rw [← o,addOrderOf_nsmul_eq_zero]
  | zero => exact smul_zero _
  | add a b _ _ ha hb => rw [smul_add,ha,hb,add_zero]
  | neg a _ ha => rw [smul_neg,ha,neg_zero]

end CatLib.SuperWitt

namespace CatLib.WZW.TypeB
open Signature
open scoped Classical
local notation "H" => SuperWitt.orderTwo
local notation "b" => SuperWitt.baseChange ℂ

/-- Differences of the odd multiples of the type B classes admit lifts
to sW₂ with separating characters on every finite subfamily. -/
theorem separated_involutions :
    ∃ y : ℕ → H, Separated pointedImage (fun i => (y i).val) := by
  choose m hm eq using isingRelation
  let x := fun i => m i ^ 3 • diagonalClass i
  have rt (i : ℕ) : 2 • x i = Witt.classOf Ising.model := by
    dsimp [x]
    rw [smul_comm,eq,Fermionic.odd_inverse (hm i)]
  have sep : Separated pointedImage (fun i => b (x i)) := by
    simpa only [x,map_nsmul,superDiagonal] using
      super_separated.odd (u:=fun i => m i ^ 3) (fun i => (hm i).pow)
  have lifts (i : ℕ) : ∃ y : H, b (x (i+1) - x 0) - y.val ∈ pointedImage := by
    have e : 2 • (x (i+1) - x 0) = 0 := by rw [smul_sub,rt,rt,sub_self]
    obtain ⟨p,hp,z,hz,g⟩ := AddSubgroup.mem_sup.mp (SuperWitt.involution _ e)
    exact ⟨⟨z,hz⟩,by rw [← g,add_sub_cancel_right];exact hp⟩
  choose y hy using lifts
  refine ⟨y,fun i s => ?_⟩
  obtain ⟨f,hf,hi,hj⟩ := sep (i+1) (insert 0 (s.image Nat.succ))
  have c (j : ℕ) : f (y j).val = f (b (x (j+1))) := by
    have t := hf (hy j)
    rw [AddMonoidHom.mem_ker,map_sub,map_sub,map_sub,hj 0 (Finset.mem_insert_self ..)
      (Nat.succ_ne_zero i).symm,sub_zero,sub_eq_zero] at t
    exact t.symm
  refine ⟨f,hf,by rwa [c],fun j h n => ?_⟩
  rw [c]
  exact hj _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)) (by omega)

theorem independent_involutions :
    ∃ y : ℕ → H, (∀ i, addOrderOf (y i) = 2) ∧
      Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, y i) := by
  obtain ⟨y,h⟩ := separated_involutions
  refine ⟨y,fun i => addOrderOf_eq_prime (SuperWitt.orderTwo_exponent _) ?_,?_⟩
  · intro z
    obtain ⟨f,_,n,_⟩ := h i ∅
    exact n (by change f (y i).val = 0; rw [z];exact map_zero _)
  intro s t eq
  apply h.sums
  have w := congrArg (H).subtype eq
  rw [map_sum,map_sum] at w
  exact congrArg (QuotientAddGroup.mk' pointedImage) w

/-- Ng–Rowell–Wang–Zhang, Theorem 7.3. -/
theorem infinite_rank : ¬ AddGroup.FG (H) := by
  intro h
  have tor : IsAddTorsion (H) := fun y =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,SuperWitt.orderTwo_exponent y⟩
  let := AddCommGroup.finite_of_fg_isAddTorsion (H) tor
  obtain ⟨y,_,inj⟩ := independent_involutions
  exact (Infinite.not_finite (α:=Finset ℕ)) (Finite.of_injective _ inj)

end CatLib.WZW.TypeB
