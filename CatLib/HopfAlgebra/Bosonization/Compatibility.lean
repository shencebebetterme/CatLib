/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:06:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Coproduct

/-! # Covariance of the smash coproduct -/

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

theorem reassoc {U E : Type u} [AddCommGroup U] [Module k U] [Coalgebra k U]
    [AddCommGroup E] [Module k E] (f : (U ⊗[k] U) ⊗[k] U →ₗ[k] E)
    {x : U} {ι : Type u} (r : Coalgebra.Repr k x ι)
    {κ τ : ι → Type u} (s : ∀ n, Coalgebra.Repr k (r.left n) (κ n))
    (t : ∀ n, Coalgebra.Repr k (r.right n) (τ n)) :
    ∑ n ∈ r.index, ∑ m ∈ (s n).index,
      f (((s n).left m ⊗ₜ[k] (s n).right m) ⊗ₜ[k] r.right n) =
    ∑ n ∈ r.index, ∑ m ∈ (t n).index,
      f ((r.left n ⊗ₜ[k] (t n).left m) ⊗ₜ[k] (t n).right m) := by
  have e := congrArg (fun z => f ((TensorProduct.assoc k U U U).symm z))
    (coassoc_apply (R := k) x)
  simp only [LinearEquiv.symm_apply_apply,← r.eq,map_sum,LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul,← (s _).eq,← (t _).eq,TensorProduct.sum_tmul,TensorProduct.tmul_sum,
    TensorProduct.assoc_symm_tmul] at e
  exact e

theorem I_mul_J (h : H) (x : V) {ι : Type u} (r : Coalgebra.Repr k h ι) :
    I b h * J b x = ∑ n ∈ r.index, J b (b.action (r.left n) x) * I b (r.right n) := by
  let s := fun n => ℛ k (r.left n)
  let t := fun n => ℛ k (r.right n)
  let f := TensorProduct.map (LinearMap.mul' k (A) ∘ₗ TensorProduct.map
    ((j b).toLinearMap ∘ₗ b.action.toLinearMap.flip x) (i b).toLinearMap) (i b).toLinearMap
  rw [I_apply b h r,Finset.sum_mul]
  simp only [J_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,
    cross_mul b (r.left _) x (s _),TensorProduct.sum_tmul,I_apply b (r.right _) (t _),
    Finset.mul_sum,one_mul]
  exact reassoc f r s t

theorem I_mul_C (h : H) (x : V) {ι : Type u} (r : Coalgebra.Repr k h ι) :
    I b h * C b x = ∑ n ∈ r.index, C b (b.action (r.left n) x) * I b (r.right n) := by
  let s := fun n => ℛ k (r.left n)
  let t := fun n => ℛ k (r.right n)
  let F := Algebra.TensorProduct.map (i b) (j b)
  let G : H →ₐ[k] D := Algebra.TensorProduct.includeRight.comp (i b)
  let R := rhsTensor k H b.coaction.coact b.action x
  let L := lhsTensor k H b.coaction.coact b.action x
  let f := ordered F G ∘ₗ R.rTensor H
  have a (n : ι) (z : H ⊗[k] V) :
      (i b (r.left n) ⊗ₜ[k] i b (r.right n)) * F z =
      ∑ m ∈ (t n).index, F (TensorProduct.map (LinearMap.mulLeft k (r.left n))
        (b.action ((t n).left m)) z) * G ((t n).right m) := by
    induction z with
    | tmul l y =>
      simp only [F,G,AlgHom.comp_apply,Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        cross_mul b _ y (t n),TensorProduct.tmul_sum,
        TensorProduct.map_tmul,LinearMap.mulLeft_apply,map_mul,mul_one]
    | add z w hz hw => simp only [map_add,mul_add,hz,hw,add_mul,Finset.sum_add_distrib]
  rw [I_apply b h r,Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => a n (b.coaction.coact x)) ?_
  refine Eq.trans (reassoc f r s t).symm ?_
  refine Eq.trans ?_ ((reassoc (ordered F G ∘ₗ L.rTensor H) r s t).trans ?_)
  · refine Finset.sum_congr rfl fun n _ => ?_
    have e : R (comul (r.left n)) = L (comul (r.left n)) :=
      (LinearMap.congr_fun ((compatible_iff k H _ _).mp b.compatible x) (r.left n)).symm
    rw [← (s n).eq,map_sum,map_sum] at e
    simp only [f,LinearMap.comp_apply,LinearMap.rTensor_tmul,ordered_tmul,
      ← Finset.sum_mul,← map_sum,e]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [I_apply b _ (t n),Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_apply]
  change F (TensorProduct.map (LinearMap.mulRight k ((t n).left m)) LinearMap.id
    (b.coaction.coact (b.action (r.left n) x))) * G ((t n).right m) =
    F (b.coaction.coact (b.action (r.left n) x)) * _
  generalize b.coaction.coact _ = z
  induction z with
  | tmul l y =>
    simp only [F,G,AlgHom.comp_apply,Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mulRight_apply,map_mul,mul_one]
  | add z w hz hw => simp only [map_add,add_mul,hz,hw]

theorem cross_delta (h : H) (x : V) :
    I b h * delta b x = ordered (delta b) (I b) (relation b h x) := by
  let r := ℛ k h
  let s := fun n => ℛ k (r.left n)
  let t := fun n => ℛ k (r.right n)
  let u := ℛ k x
  rw [delta_apply b x u,Finset.mul_sum,relation_apply b h x r,map_sum]
  change _ = ∑ n ∈ r.index, ordered (J b) (C b)
    (comul (b.action (r.left n) x)) * I b (r.right n)
  simp only [b.comul_action (r.left _) (s _) x,← u.eq,map_sum,Finset.sum_mul]
  conv_rhs =>
    arg 2; ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := r.index)]
  refine Finset.sum_congr rfl fun l _ => ?_
  let f := LinearMap.mul' k (D) ∘ₗ TensorProduct.map
    (ordered (J b) (C b) ∘ₗ TensorProduct.map (b.action.toLinearMap.flip (u.left l))
      (b.action.toLinearMap.flip (u.right l))) (I b).toLinearMap
  refine Eq.trans ?_ (reassoc f r s t).symm
  rw [← mul_assoc (I b h),I_mul_J b _ _ r,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc (J b _),I_mul_C b _ _ (t n),Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc (J b _)]
  rfl

def coproduct : Smash b →ₐ[k] D :=
  OrderedPresentation.lift (relation b) (delta b) (I b) (cross_delta b)

theorem coproduct_i (h : H) : coproduct b (i b h) = I b h := by rw [coproduct,i,lift_right]

theorem coproduct_j (x : V) : coproduct b (j b x) = delta b x := by rw [coproduct,j,lift_left]

end CatLib.YetterDrinfeld.Bosonization
