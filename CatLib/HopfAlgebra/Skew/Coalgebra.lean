/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:33:03 +08:00
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Direct sum coalgebra on a skew group algebra -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf
open SkewMonoidAlgebra Coalgebra
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {A F : Type*} [AddCommGroup A] [Module k A]
local notation "H" => SkewMonoidAlgebra A F

def place (g : F) : A →ₗ[k] H where
  toFun := single g
  map_add' _ _ := single_add ..
  map_smul' _ _ := (smul_single ..).symm

@[simp] theorem place_apply (g : F) (a : A) : place k g a = single g a := rfl

def extend {V : Type*} [AddCommGroup V] [Module k V] (f : F → A →ₗ[k] V) :
    (H) →ₗ[k] V :=
  (Finsupp.lsum k f).comp coeffLinearEquiv.toLinearMap

@[simp] theorem extend_single {V : Type*} [AddCommGroup V] [Module k V] (f : F → A →ₗ[k] V)
    (g : F) (x : A) : extend k f (single g x) = f g x := by
  change Finsupp.lsum k f (Finsupp.single g x) = _
  simp

variable [Coalgebra k A]

def delta : (H) →ₗ[k] ((H) ⊗[k] (H)) :=
  extend k fun g => TensorProduct.map (place k g) (place k g) ∘ₗ comul

def epsilon : (H) →ₗ[k] k := extend k fun _ => counit

@[simp] theorem delta_single (g : F) (x : A) : delta k (single g x) =
    TensorProduct.map (place k g) (place k g) (comul x) := by simp [delta]

@[simp] theorem epsilon_single (g : F) (x : A) :
    epsilon k (single g x) = counit x := by simp [epsilon]

scoped instance coalgebra : Coalgebra k (H) where
  comul := delta k
  counit := epsilon k
  coassoc := by
    apply LinearMap.ext
    intro x
    induction x using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single g a =>
      let p := place k (A := A) g
      let q := TensorProduct.map p p
      let r := TensorProduct.map p q
      have l (t : A ⊗[k] A) :
          TensorProduct.assoc k (H) (H) (H) ((delta k).rTensor (H) (q t)) =
          r (TensorProduct.assoc k A A A ((comul (R := k)).rTensor A t)) := by
        induction t with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul u v =>
          simp only [r,q,p,TensorProduct.map_tmul,LinearMap.rTensor_tmul,
            place_apply,delta_single]
          generalize comul (R := k) u = z
          induction z with
          | tmul b c => rfl
          | add b c hb hc => simp only [map_add,TensorProduct.add_tmul,hb,hc]
      have w (t : A ⊗[k] A) :
          (delta k).lTensor (H) (q t) = r ((comul (R := k)).lTensor A t) := by
        induction t with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul u v =>
          simp only [r,q,p,TensorProduct.map_tmul,LinearMap.lTensor_tmul,
            place_apply,delta_single]
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,delta_single]
      rw [l,coassoc_apply,w]
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    induction x using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single g a =>
      let p := place k (A := A) g
      have e (t : A ⊗[k] A) :
          (epsilon k).rTensor (H) (TensorProduct.map p p t) =
          p.lTensor k ((counit (R := k)).rTensor A t) := by
        induction t with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul u v => simp [p]
      rw [LinearMap.comp_apply,delta_single,e,rTensor_counit_comul,LinearMap.lTensor_tmul]
      rfl
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    induction x using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single g a =>
      let p := place k (A := A) g
      have e (t : A ⊗[k] A) :
          (epsilon k).lTensor (H) (TensorProduct.map p p t) =
          p.rTensor k ((counit (R := k)).lTensor A t) := by
        induction t with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul u v => simp [p]
      rw [LinearMap.comp_apply,delta_single,e,lTensor_counit_comul,LinearMap.rTensor_tmul]
      rfl

@[simp] theorem comul_single (g : F) (a : A) :
    comul (R := k) (single g a) =
      TensorProduct.map (place k g) (place k g) (comul a) := delta_single k g a

@[simp] theorem counit_single (g : F) (a : A) :
    counit (R := k) (single g a) = counit (R := k) a := epsilon_single k g a

end CatLib.SkewHopf
