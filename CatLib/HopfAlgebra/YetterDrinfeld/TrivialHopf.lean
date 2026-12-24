/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:18:54 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.BraidedHopfAlgebra

/-! # Ordinary Hopf algebras with trivial Yetter–Drinfeld structure -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.TrivialHopf
open Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable (k : Type u) (H : Type v) (V : Type w) [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [HopfAlgebra k V]

def action : H →ₐ[k] Module.End k V :=
  (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H)

theorem act (h : H) (x : V) : action k H V h x = counit (R := k) h • x := rfl

def coaction : LeftCoaction k H V where
  coact := TensorProduct.mk k H V 1
  coassoc := by
    apply LinearMap.ext
    intro x
    change (1 : H) ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x) =
      TensorProduct.assoc k H H V (comul (1 : H) ⊗ₜ[k] x)
    rw [Bialgebra.comul_one]
    rfl
  counit := by
    apply LinearMap.ext
    intro x
    change counit (R := k) (1 : H) ⊗ₜ[k] x = (1 : k) ⊗ₜ[k] x
    rw [Bialgebra.counit_one]

theorem coact (x : V) : (coaction k H V).coact x = (1 : H) ⊗ₜ[k] x := rfl

theorem compatible : Compatible k H (coaction k H V).coact (action k H V) := by
  apply (compatible_iff k H _ _).mpr
  intro x
  apply LinearMap.ext
  intro h
  let r := ℛ k h
  rw [lhs_apply k H _ _ x h r,rhs_apply k H _ _ x h r]
  simp only [coact,act,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearMap.mulRight_apply,LinearMap.mulLeft_apply,smul_mul_assoc,one_mul,mul_one,← TensorProduct.smul_tmul,
    ← TensorProduct.sum_tmul,sum_counit_smul]
  have e := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq r)
  simp only [map_sum,TensorProduct.rid_tmul,one_smul] at e
  rw [e]

theorem weights (h : H) {ι : Type v} (r : Coalgebra.Repr k h ι) :
    ∑ n ∈ r.index, counit (R := k) (r.left n) * counit (R := k) (r.right n) =
      counit (R := k) h := by
  simpa only [map_sum,map_smul,smul_eq_mul] using
    congrArg (counit (R := k)) (sum_counit_smul r)

theorem diagonal (z : V ⊗[k] V) :
    diagonalCoaction k H (coaction k H V).coact z = (1 : H) ⊗ₜ[k] z := by
  induction z with
  | tmul x y =>
    change ((1 : H)*1) ⊗ₜ[k] (x ⊗ₜ[k] y) = _
    rw [one_mul]
  | add s t hs ht => simp only [map_add,hs,ht,TensorProduct.tmul_add]

theorem crossing (x y : V) :
    crossingOnVectors k H (coaction k H V).coact (action k H V) x y = y ⊗ₜ[k] x := by
  change (action k H V (1 : H)) y ⊗ₜ[k] x = _
  rw [map_one]
  rfl

def braided : BraidedHopfAlgebra k H V where
  action := action k H V
  coaction := coaction k H V
  compatible := compatible k H V
  action_one h := act k H V h 1
  action_mul h _ r x y := by
    simp only [act,smul_mul_assoc,mul_smul_comm,← mul_smul,← Finset.sum_smul]
    simp only [mul_comm (counit (R := k) (r.right _) : k) _,weights k H h r]
  coaction_one := rfl
  coaction_mul x y := by rw [coact,coact,coact,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  counit_action h x := by rw [act,map_smul,smul_eq_mul]
  counit_colinear _ := rfl
  comul_action h _ r x := by
    have e (a c : H) (z : V ⊗[k] V) :
        TensorProduct.map (action k H V a) (action k H V c) z =
        (counit (R := k) a * counit (R := k) c) • z := by
      induction z with
      | tmul u v => rw [TensorProduct.map_tmul,act,act,TensorProduct.smul_tmul',
          TensorProduct.tmul_smul,mul_smul,smul_comm,TensorProduct.smul_tmul']
      | add z w hz hw => simp only [map_add,hz,hw,smul_add]
    simp only [act,map_smul,e,← Finset.sum_smul,weights k H h r]
  comul_colinear x := diagonal k H V (comul x)
  counit_one := Bialgebra.counit_one
  counit_mul := Bialgebra.counit_mul
  comul_one := Bialgebra.comul_one
  comul_mul x y _ _ r s := by
    rw [Bialgebra.comul_mul,← r.eq,← s.eq,Finset.sum_mul]
    simp only [Finset.mul_sum,crossing,TensorProduct.map_tmul,
      LinearMap.mulLeft_apply,LinearMap.mulRight_apply,Algebra.TensorProduct.tmul_mul_tmul]
  antipode := HopfAlgebra.antipode k
  antipode_action h x := by rw [act,act,map_smul]
  antipode_colinear _ := rfl
  id_mul_antipode := LinearMap.id_mul_antipode
  antipode_mul_id := LinearMap.antipode_mul_id

end CatLib.YetterDrinfeld.TrivialHopf
