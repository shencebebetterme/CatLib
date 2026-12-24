/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:08:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Compatibility

/-! # Coassociativity of the smash coproduct -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.Bosonization
open Coalgebra OrderedPresentation
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H V : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [Algebra k V] [Coalgebra k V] (b : BraidedHopfAlgebra k H V)

local notation "A" => Smash b
local notation "D" => (Smash b ⊗[k] Smash b)
local notation "T" => (Smash b ⊗[k] (Smash b ⊗[k] Smash b))

def first : D →ₐ[k] T :=
  (Algebra.TensorProduct.assoc k k k (A) (A) (A)).toAlgHom.comp
    (Algebra.TensorProduct.map (coproduct b) (AlgHom.id k (A)))

def last : D →ₐ[k] T := Algebra.TensorProduct.map (AlgHom.id k (A)) (coproduct b)

def insert : D →ₐ[k] T :=
  (Algebra.TensorProduct.assoc k k k (A) (A) (A)).toAlgHom.comp
    Algebra.TensorProduct.includeLeft

theorem first_apply (a c : A) : first b (a ⊗ₜ[k] c) =
    TensorProduct.assoc k (A) (A) (A) (coproduct b a ⊗ₜ[k] c) := rfl

theorem last_apply (a c : A) : last b (a ⊗ₜ[k] c) = a ⊗ₜ[k] coproduct b c := rfl

theorem insert_apply (a c : A) : insert b (a ⊗ₜ[k] c) = a ⊗ₜ[k] (c ⊗ₜ[k] (1 : A)) := rfl

def P : V →ₐ[k] T := (insert b).comp (C b)
def Q : V →ₐ[k] T := (first b).comp (C b)

theorem Q_apply (x : V) : Q b x =
    TensorProduct.map (i b).toLinearMap (C b).toLinearMap (b.coaction.coact x) := by
  have a (t : H ⊗[k] H) (y : V) :
      TensorProduct.assoc k (A) (A) (A)
        (Algebra.TensorProduct.map (i b) (i b) t ⊗ₜ[k] j b y) =
      TensorProduct.map (i b).toLinearMap (Algebra.TensorProduct.map (i b) (j b)).toLinearMap
        (TensorProduct.assoc k H H V (t ⊗ₜ[k] y)) := by
    induction t with
    | tmul h l => rfl
    | add z w hz hw => simp only [map_add,TensorProduct.add_tmul,hz,hw]
  have e (t : H ⊗[k] V) :
      first b (Algebra.TensorProduct.map (i b) (j b) t) =
      TensorProduct.map (i b).toLinearMap (Algebra.TensorProduct.map (i b) (j b)).toLinearMap
        (TensorProduct.assoc k H H V ((comul (R := k)).rTensor V t)) := by
    induction t with
    | tmul h y =>
      rw [Algebra.TensorProduct.map_tmul,first_apply,coproduct_i]
      exact a (comul h) y
    | add z w hz hw => simp only [map_add,hz,hw]
  have h := LinearMap.congr_fun b.coaction.coassoc x
  change b.coaction.coact.lTensor H (b.coaction.coact x) =
    TensorProduct.assoc k H H V ((comul (R := k)).rTensor V (b.coaction.coact x)) at h
  rw [Q,AlgHom.comp_apply,C_apply,e,← h,LinearMap.map_lTensor]
  rfl

theorem last_C (x : V) : last b (C b x) = ordered (P b) (Q b) (comul x) := by
  let F := TensorProduct.map (i b).toLinearMap (ordered (J b) (C b))
  have e (z : H ⊗[k] V) :
      last b (Algebra.TensorProduct.map (i b) (j b) z) =
        F ((comul (R := k)).lTensor H z) := by
    induction z with
    | tmul h y => rw [Algebra.TensorProduct.map_tmul,last_apply,coproduct_j]; rfl
    | add z w hz hw => simp only [map_add,hz,hw]
  rw [C_apply,e,← b.comul_colinear]
  generalize comul (R := k) x = t
  induction t with
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul y z =>
    rw [ordered_tmul,Q_apply,P,AlgHom.comp_apply,C_apply,diagonalCoaction,
      LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul]
    generalize b.coaction.coact y = u
    generalize b.coaction.coact z = v
    induction u with
    | add u w hu hw => simp only [TensorProduct.add_tmul,map_add,add_mul,hu,hw]
    | tmul h a =>
      induction v with
      | add v w hv hw => simp only [TensorProduct.tmul_add,map_add,mul_add,hv,hw]
      | tmul l c =>
        change i b (h*l) ⊗ₜ[k] (J b a * C b c) =
          insert b (i b h ⊗ₜ[k] j b a) * (i b l ⊗ₜ[k] C b c)
        rw [insert_apply,Algebra.TensorProduct.tmul_mul_tmul,map_mul,J_apply]

theorem last_J (x : V) : last b (J b x) = insert b (J b x) := by
  rw [J_apply,last_apply,map_one,insert_apply]
  rfl

theorem first_J (x : V) : first b (J b x) = insert b (delta b x) := by
  rw [J_apply,first_apply,coproduct_j]
  rfl

theorem coassoc_j (x : V) :
    first b (coproduct b (j b x)) = last b (coproduct b (j b x)) := by
  let r := ℛ k x
  let s := fun n => ℛ k (r.left n)
  let t := fun n => ℛ k (r.right n)
  let g := LinearMap.mul' k (T) ∘ₗ TensorProduct.map
    ((insert b).toLinearMap ∘ₗ ordered (J b) (C b)) (Q b).toLinearMap
  rw [coproduct_j,delta_apply b x r]
  rw [map_sum,map_sum]
  refine Eq.trans ?_ ((reassoc g r s t).trans ?_)
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul,first_J,delta_apply b _ (s n),map_sum,Finset.sum_mul _ _ (first b _)]
    rfl
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul,last_J,last_C,← (t n).eq,map_sum,Finset.mul_sum _ _ (insert b _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  change insert b (J b (r.left n) * C b ((t n).left m)) * Q b ((t n).right m) = _
  rw [map_mul,mul_assoc (insert b _)]
  rfl

theorem coassoc_i (h : H) :
    first b (coproduct b (i b h)) = last b (coproduct b (i b h)) := by
  let r := ℛ k h
  let s := fun n => ℛ k (r.left n)
  let t := fun n => ℛ k (r.right n)
  let g := (TensorProduct.assoc k (A) (A) (A)).toLinearMap ∘ₗ TensorProduct.map
    (TensorProduct.map (i b).toLinearMap (i b).toLinearMap) (i b).toLinearMap
  rw [coproduct_i,I_apply b h r]
  simp only [map_sum,first_apply,last_apply,coproduct_i,
    I_apply b (r.left _) (s _),I_apply b (r.right _) (t _),TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  exact reassoc g r s t

end CatLib.YetterDrinfeld.Bosonization
