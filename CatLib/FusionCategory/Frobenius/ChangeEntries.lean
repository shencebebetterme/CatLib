/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:27:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeLattice

/-! # Covariant and contravariant basis change on elementary operations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open Module Matrix
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {k : Type} [Field k] {V W Z : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : Basis I k V) (b : Basis J k W) (g : (Matrix I I k)ˣ) (h : (Matrix J J k)ˣ)

theorem change_repr (x : V) (i : I) :
    (change a g).repr x i = ∑ j, g.val i j * a.repr x j := by
  have he (j : I) : (change a g).repr (a j) i = g.val i j :=
    congrArg (fun m => m.val i j) (transition_change a g)
  conv_lhs => rw [← a.sum_repr x]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,he,
    mul_comm]

theorem change_apply (i : I) :
    change a g i = ∑ j, g.inv j i • a j := by
  have he (j : I) : a.repr (change a g i) j = g.inv j i :=
    congrArg (fun m => m.inv j i) (transition_change a g)
  simpa only [he] using (a.sum_repr (change a g i)).symm

theorem change_bilinear (L : V →ₗ[k] W →ₗ[k] Z) (i : I) (j : J) :
    L (change a g i) (change b h j) =
      ∑ t : I × J, (g.inv t.1 i * h.inv t.2 j) • L (a t.1) (b t.2) := by
  rw [change_apply,change_apply,Fintype.sum_prod_type,map_sum L,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,map_sum,mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem change_tensor_repr (x : V ⊗[k] W) (i : I) (j : J) :
    ((change a g).tensorProduct (change b h)).repr x (i,j) =
      ∑ t : I × J, (g.val i t.1 * h.val j t.2) * (a.tensorProduct b).repr x t := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy,mul_add,Finset.sum_add_distrib]
  | tmul x y =>
    rw [Basis.tensorProduct_repr_tmul_apply,change_repr,change_repr,Fintype.sum_prod_type,
      smul_eq_mul,mul_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Basis.tensorProduct_repr_tmul_apply,smul_eq_mul]
    ring

end CatLib.Frobenius.FusionTree
