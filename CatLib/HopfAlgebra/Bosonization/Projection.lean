/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:13:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Bialgebra

/-! # Two coalgebra projections of the smash bialgebra -/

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

theorem p_first_j (x : V) :
    (p b).rTensor (A) (coproduct b (j b x)) = (j b).toLinearMap.lTensor V (comul x) := by
  have a (y : V) (z : H ⊗[k] V) :
      (p b).rTensor (A) (J b y * Algebra.TensorProduct.map (i b) (j b) z) =
      y ⊗ₜ[k] TensorProduct.lid k (A) (L b (Algebra.TensorProduct.map (i b) (j b) z)) := by
    induction z with
    | tmul h w =>
      simp only [L,J_apply,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        one_mul,LinearMap.rTensor_tmul,p_right,p_j,counit_i,AlgHom.id_apply,
        TensorProduct.lid_tmul,TensorProduct.smul_tmul]
    | add u v hu hv => simp only [map_add,mul_add,hu,hv,TensorProduct.tmul_add]
  have e (y w : V) : (p b).rTensor (A) (J b y * C b w) = y ⊗ₜ[k] j b w := by
    rw [C_apply,a,← C_apply,L_C,TensorProduct.lid_tmul,one_smul]
  let r := ℛ k x
  rw [coproduct_j,delta_apply b x r,← r.eq]
  simp only [map_sum,e,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply]

theorem p_first_mul (z : D) (h : H) :
    (p b).rTensor (A) (z * I b h) =
      (LinearMap.mulRight k (i b h)).lTensor V ((p b).rTensor (A) z) := by
  let r := ℛ k h
  induction z with
  | tmul a c =>
    rw [I_apply b h r,Finset.mul_sum,map_sum,LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul,LinearMap.mulRight_apply]
    simp only [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.rTensor_tmul,p_right,
      TensorProduct.smul_tmul,← mul_smul_comm,← map_smul (i b),← TensorProduct.tmul_sum,
      ← Finset.mul_sum,← map_sum,sum_counit_smul]
  | add z w hz hw => simp only [map_add,add_mul,hz,hw]

theorem p_first (x : V) (h : H) {ι : Type u} (r : Coalgebra.Repr k x ι) :
    (p b).rTensor (A) (comul (j b x * i b h)) =
      ∑ n ∈ r.index, r.left n ⊗ₜ[k] (j b (r.right n) * i b h) := by
  rw [comul_eq,map_mul,coproduct_i,p_first_mul,p_first_j,← r.eq,map_sum,map_sum]
  rfl

theorem π_first_j (x : V) :
    (π b).toLinearMap.rTensor (A) (coproduct b (j b x)) =
      (j b).toLinearMap.lTensor H (b.coaction.coact x) := by
  have a (y : V) (z : H ⊗[k] V) :
      (π b).toLinearMap.rTensor (A) (J b y * Algebra.TensorProduct.map (i b) (j b) z) =
      counit (R := k) y • (j b).toLinearMap.lTensor H z := by
    induction z with
    | tmul h w =>
      simp [J_apply,Algebra.TensorProduct.tmul_mul_tmul,π_i,π_j,← Algebra.smul_def,TensorProduct.smul_tmul']
    | add u v hu hv => simp only [map_add,mul_add,hu,hv,smul_add]
  let r := ℛ k x
  rw [coproduct_j,delta_apply b x r,map_sum]
  simp only [C_apply,a,← map_smul,← map_sum,sum_counit_smul]

theorem π_comul_j (x : V) :
    Algebra.TensorProduct.map (π b) (π b) (coproduct b (j b x)) =
      comul (R := k) (π b (j b x)) := by
  change TensorProduct.map (π b).toLinearMap (π b).toLinearMap
    (coproduct b (j b x)) = _
  rw [← LinearMap.lTensor_comp_rTensor,LinearMap.comp_apply,π_first_j,π_j,Bialgebra.comul_algebraMap]
  have e (z : H ⊗[k] V) :
      (π b).toLinearMap.lTensor H ((j b).toLinearMap.lTensor H z) =
        (Algebra.ofId k H).toLinearMap.lTensor H ((counit (R := k)).lTensor H z) := by
    induction z with
    | tmul h y => simp [π_j]
    | add u v hu hv => simp only [map_add,hu,hv]
  rw [e,b.counit_colinear,LinearMap.lTensor_tmul]
  change (1 : H) ⊗ₜ[k] algebraMap k H (counit x) = _
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
  rfl

theorem π_comul_i (h : H) :
    Algebra.TensorProduct.map (π b) (π b) (coproduct b (i b h)) =
      comul (R := k) (π b (i b h)) := by
  let r := ℛ k h
  rw [coproduct_i,I_apply b h r,π_i,← r.eq]
  simp only [map_sum,Algebra.TensorProduct.map_tmul,π_i]

def projection : Smash b →ₐc[k] H :=
  BialgHom.ofAlgHom (π b) rfl (hom_ext (relation b) (π_comul_j b) (π_comul_i b))

@[elab_as_elim] theorem induction {M : Smash b → Prop} (a : Smash b)
    (prod : ∀ x h, M (j b x * i b h)) (add : ∀ x y, M x → M y → M (x+y)) : M a := by
  obtain ⟨t,rfl⟩ := ordered_surjective (relation b) a
  induction t with
  | tmul x h => exact prod x h
  | add s t hs ht => rw [map_add]; exact add _ _ hs ht

theorem counit_p (a : A) : counit (R := k) (p b a) = counit (R := k) a := by
  induction a using induction b with
  | prod x h =>
    rw [p_right,p_j,map_smul,counit_eq,map_mul,counit_j,counit_i,smul_eq_mul,mul_comm]
  | add s t hs ht => simp only [map_add,hs,ht]

theorem comul_p (a : A) :
    TensorProduct.map (p b) (p b) (comul a) = comul (p b a) := by
  induction a using induction b with
  | prod x h =>
    let r := ℛ k x
    rw [← LinearMap.lTensor_comp_rTensor]
    simp only [LinearMap.comp_apply,p_first b x h r,map_sum,LinearMap.lTensor_tmul,
      p_right,p_j,map_smul,← r.eq,Finset.smul_sum,TensorProduct.tmul_smul]
  | add s t hs ht => simp only [map_add,hs,ht]

def forget : Smash b →ₗc[k] V := ⟨p b,LinearMap.ext (counit_p b),LinearMap.ext (comul_p b)⟩

def tensor : Smash b →ₗ[k] V ⊗[k] H :=
  TensorProduct.map (p b) (π b).toLinearMap ∘ₗ comul

theorem tensor_prod (x : V) (h : H) : tensor b (j b x * i b h) = x ⊗ₜ[k] h := by
  let r := ℛ k x
  have e := congrArg ((LinearMap.toSpanSingleton k H h).lTensor V) (sum_tmul_counit_eq r)
  rw [tensor,LinearMap.comp_apply,← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply,p_first b x h r]
  simpa only [map_sum,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,map_mul,
    π_i,π_j,← Algebra.smul_def,LinearMap.toSpanSingleton_apply,one_smul] using e

def normal : Smash b ≃ₗ[k] V ⊗[k] H := LinearEquiv.ofLinearMap (tensor b) (ordered (j b) (i b))
  (by
    apply LinearMap.ext
    intro t
    induction t with
    | tmul x h => exact tensor_prod b x h
    | add u v hu hv => simp only [map_add,hu,hv])
  (by
    apply LinearMap.ext
    intro a
    induction a using induction b with
    | prod x h => rw [LinearMap.comp_apply,tensor_prod,ordered_tmul]; rfl
    | add u v hu hv => simp only [map_add,hu,hv])

end CatLib.YetterDrinfeld.Bosonization
