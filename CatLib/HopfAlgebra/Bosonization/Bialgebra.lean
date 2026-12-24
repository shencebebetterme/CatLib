/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:11:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Coassociative

/-! # The smash bialgebra and its Hopf subalgebra -/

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

def counitAlg : Smash b →ₐ[k] k := (Bialgebra.counitAlgHom k H).comp (π b)

theorem counit_i (h : H) : counitAlg b (i b h) = counit (R := k) h := by
  rw [counitAlg,AlgHom.comp_apply,π_i]
  rfl

theorem counit_j (x : V) : counitAlg b (j b x) = counit (R := k) x := by
  rw [counitAlg,AlgHom.comp_apply,π_j]
  exact Bialgebra.counit_algebraMap _

def L : D →ₐ[k] k ⊗[k] (A) := Algebra.TensorProduct.map (counitAlg b) (AlgHom.id k (A))
def R : D →ₐ[k] (A) ⊗[k] k := Algebra.TensorProduct.map (AlgHom.id k (A)) (counitAlg b)

theorem L_C (x : V) : L b (C b x) = (1 : k) ⊗ₜ[k] j b x := by
  have a (z : H ⊗[k] V) : L b (Algebra.TensorProduct.map (i b) (j b) z) =
      (j b).toLinearMap.lTensor k ((counit (R := k)).rTensor V z) := by
    induction z with
    | tmul h y => simp [L,counit_i]
    | add u v hu hv => simp only [map_add,hu,hv]
  have e : (counit (R := k)).rTensor V (b.coaction.coact x) = 1 ⊗ₜ[k] x :=
    LinearMap.congr_fun b.coaction.counit x
  rw [C_apply,a,e]
  rfl

theorem R_C (x : V) : R b (C b x) = (1 : A) ⊗ₜ[k] counit x := by
  have a (z : H ⊗[k] V) : R b (Algebra.TensorProduct.map (i b) (j b) z) =
      (i b).toLinearMap.rTensor k ((counit (R := k)).lTensor H z) := by
    induction z with
    | tmul h y => simp [R,counit_j]
    | add u v hu hv => simp only [map_add,hu,hv]
  rw [C_apply,a,b.counit_colinear,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one]

theorem left_j (x : V) : L b (coproduct b (j b x)) = (1 : k) ⊗ₜ[k] j b x := by
  let r := ℛ k x
  rw [coproduct_j,delta_apply b x r]
  simp only [map_sum,map_mul,L_C,J_apply]
  simp [L,counit_j,Algebra.TensorProduct.tmul_mul_tmul]

theorem right_j (x : V) : R b (coproduct b (j b x)) = j b x ⊗ₜ[k] (1 : k) := by
  let r := ℛ k x
  rw [coproduct_j,delta_apply b x r]
  simp only [map_sum,map_mul,R_C,J_apply]
  simp [R,Algebra.TensorProduct.tmul_mul_tmul]

theorem left_i (h : H) : L b (coproduct b (i b h)) = (1 : k) ⊗ₜ[k] i b h := by
  let r := ℛ k h
  rw [coproduct_i,I_apply b h r]
  simp [L,counit_i]

theorem right_i (h : H) : R b (coproduct b (i b h)) = i b h ⊗ₜ[k] (1 : k) := by
  let r := ℛ k h
  rw [coproduct_i,I_apply b h r]
  simp [R,counit_i]

instance bialgebra : Bialgebra k (Smash b) := by
  refine Bialgebra.ofAlgHom (coproduct b) (counitAlg b) ?_ ?_ ?_
  · exact hom_ext (relation b) (coassoc_j b) (coassoc_i b)
  · exact hom_ext (relation b) (left_j b) (left_i b)
  · exact hom_ext (relation b) (right_j b) (right_i b)

theorem comul_eq (a : A) : comul (R := k) a = coproduct b a := rfl
theorem counit_eq (a : A) : counit (R := k) a = counitAlg b a := rfl

def inclusion : H →ₐc[k] Smash b :=
  BialgHom.ofAlgHom (i b) (AlgHom.ext (counit_i b))
    (AlgHom.ext fun h => (coproduct_i b h).symm)

end CatLib.YetterDrinfeld.Bosonization
