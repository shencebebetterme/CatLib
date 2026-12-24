/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:05:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Algebra

/-! # The coproduct on the braided factor of the smash product -/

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

def J : V →ₐ[k] D := Algebra.TensorProduct.includeLeft.comp (j b)

def C : V →ₐ[k] D := (Algebra.TensorProduct.map (i b) (j b)).comp
  (AlgHom.ofLinearMap b.coaction.coact b.coaction_one b.coaction_mul)

def I : H →ₐ[k] D := (Algebra.TensorProduct.map (i b) (i b)).comp
  (Bialgebra.comulAlgHom k H)

theorem I_apply (h : H) {ι : Type u} (r : Coalgebra.Repr k h ι) :
    I b h = ∑ n ∈ r.index, i b (r.left n) ⊗ₜ[k] i b (r.right n) := by
  change Algebra.TensorProduct.map (i b) (i b) (comul h) = _
  rw [← r.eq,map_sum]
  rfl

theorem C_apply (x : V) :
    C b x = Algebra.TensorProduct.map (i b) (j b) (b.coaction.coact x) := rfl

theorem J_apply (x : V) : J b x = j b x ⊗ₜ[k] (1 : A) := rfl

theorem C_mul_J (x y : V) : C b x * J b y =
    ordered (J b) (C b) (crossingOnVectors k H b.coaction.coact b.action x y) := by
  let f := ordered (J b) (Algebra.TensorProduct.map (i b) (j b)) ∘ₗ
    TensorProduct.map (b.action.toLinearMap.flip y) LinearMap.id
  have a (t : H ⊗[k] V) :
      Algebra.TensorProduct.map (i b) (j b) t * J b y =
        f (TensorProduct.assoc k H H V ((comul (R := k)).rTensor V t)) := by
    induction t with
    | tmul h z =>
      let r := ℛ k h
      simp only [Algebra.TensorProduct.map_tmul,J_apply,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,cross_mul b h y r,LinearMap.rTensor_tmul,← r.eq,TensorProduct.sum_tmul,map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [f,J_apply]
    | add s t hs ht => simp only [map_add,add_mul,hs,ht]
  have h := LinearMap.congr_fun b.coaction.coassoc x
  change b.coaction.coact.lTensor H (b.coaction.coact x) =
    TensorProduct.assoc k H H V ((comul (R := k)).rTensor V (b.coaction.coact x)) at h
  rw [C_apply,a,← h,crossingOnVectors]
  generalize b.coaction.coact x = t
  induction t with
  | tmul h z => rfl
  | add s t hs ht => simp only [map_add,hs,ht]

theorem delta_mul (x y : V) :
    ordered (J b) (C b) (comul (x*y)) =
      ordered (J b) (C b) (comul x) * ordered (J b) (C b) (comul y) := by
  let r := ℛ k x
  let s := ℛ k y
  rw [b.comul_mul x y r s,← r.eq,← s.eq,map_sum,map_sum,map_sum,Finset.sum_mul]
  simp only [map_sum,Finset.mul_sum,ordered_map_mul,← C_mul_J,ordered_tmul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
    rw [mul_assoc (J b (r.left m)) _ (C b (s.right n)),
      mul_assoc (J b (r.left m)) (C b (r.right m)),mul_assoc (C b (r.right m))]

theorem delta_one : ordered (J b) (C b) (comul 1) = 1 := by
  rw [b.comul_one,ordered_tmul,show J b 1 = (1 : D) from (J b).map_one,
    show C b 1 = (1 : D) from (C b).map_one]
  exact one_mul (1 : D)

def delta : V →ₐ[k] D :=
  AlgHom.ofLinearMap (ordered (J b) (C b) ∘ₗ comul) (delta_one b) (delta_mul b)

theorem delta_apply (x : V) {ι : Type u} (r : Coalgebra.Repr k x ι) :
    delta b x = ∑ n ∈ r.index, J b (r.left n) * C b (r.right n) := by
  change ordered (J b) (C b) (comul x) = _
  rw [← r.eq,map_sum]
  rfl

end CatLib.YetterDrinfeld.Bosonization
