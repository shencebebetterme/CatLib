/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:00:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Tensor
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Descent of Hopf identities along a basis comparison

Once the coproduct, counit and antipode preserve a smaller ring of
coefficients, their identities are reflected by the injective comparison
on the appropriate tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.BasisModel
open Module Coalgebra Bialgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k K : Type*} [CommRing k] [IsDomain k] [Field K] [Algebra k K] [Module.IsTorsionFree k K]
    {A H ι : Type*} [Ring A] [Algebra k A] [Ring H] [HopfAlgebra K H]
    [Algebra k H] [IsScalarTower k K H] (m : BasisModel k K ι A H)
    (unit : m.incl 1 = 1) (mul : ∀ x y, m.incl (x*y) = m.incl x * m.incl y)
    (d : A →ₗ[k] A ⊗[k] A) (e : A →ₗ[k] k) (s : A →ₗ[k] A)
    (hd : ∀ x, (m.tensor m).incl (d x) = comul (R := K) (m.incl x))
    (he : ∀ x, algebraMap k K (e x) = counit (R := K) (m.incl x))
    (hs : ∀ x, m.incl (s x) = antipode K (m.incl x))

/-- Descend the Hopf structure along a comparison preserving all its maps. -/
@[instance_reducible] def hopfAlgebra : HopfAlgebra k A := by
  let a := m.tensor m
  let c := scalar k K
  have deR (t : A ⊗[k] A) : (a.tensor m).incl (d.rTensor A t) =
      (comul (R := K)).rTensor H (a.incl t) :=
    tensor_map m m a m d _ hd .id .id (fun _ => rfl) t
  have deL (t : A ⊗[k] A) : (m.tensor a).incl (d.lTensor A t) =
      (comul (R := K)).lTensor H (a.incl t) :=
    tensor_map m m m a .id .id (fun _ => rfl) d _ hd t
  have ceR (t : A ⊗[k] A) : (c.tensor m).incl (e.rTensor A t) =
      (counit (R := K)).rTensor H (a.incl t) :=
    tensor_map m m c m e _ he .id .id (fun _ => rfl) t
  have ceL (t : A ⊗[k] A) : (m.tensor c).incl (e.lTensor A t) =
      (counit (R := K)).lTensor H (a.incl t) :=
    tensor_map m m m c .id .id (fun _ => rfl) e _ he t
  let coal : Coalgebra k A := {
    comul := d
    counit := e
    coassoc := by
      refine LinearMap.ext fun x => (m.tensor a).injective ?_
      change (m.tensor a).incl (TensorProduct.assoc k A A A (d.rTensor A (d x))) = (m.tensor a).incl (d.lTensor A (d x))
      rw [m.assoc m m,deR,deL,hd]
      exact coassoc_apply _
    rTensor_counit_comp_comul := by
      refine LinearMap.ext fun x => (c.tensor m).injective ?_
      change (c.tensor m).incl (e.rTensor A (d x)) = (c.tensor m).incl (1 ⊗ₜ[k] x)
      rw [ceR,hd,rTensor_counit_comul,tensor_incl_tmul]
      simp [c,scalar]
    lTensor_counit_comp_comul := by
      refine LinearMap.ext fun x => (m.tensor c).injective ?_
      change (m.tensor c).incl (e.lTensor A (d x)) = (m.tensor c).incl (x ⊗ₜ[k] 1)
      rw [ceL,hd,lTensor_counit_comul,tensor_incl_tmul]
      simp [c,scalar] }
  let bial : Bialgebra k A := Bialgebra.mk' k A
    (by apply FaithfulSMul.algebraMap_injective k K; change algebraMap k K (e 1) = _; rw [he,unit,counit_one,map_one])
    (fun {x y} => by
      apply FaithfulSMul.algebraMap_injective k K
      change algebraMap k K (e (x*y)) = algebraMap k K (e x * e y)
      rw [he,mul,counit_mul,map_mul,he,he])
    (by apply a.injective; change a.incl (d 1) = _; rw [hd,unit,Bialgebra.comul_one,Algebra.TensorProduct.one_def,
          Algebra.TensorProduct.one_def,tensor_incl_tmul,unit])
    (fun {x y} => by
      apply a.injective
      change a.incl (d (x*y)) = a.incl (d x * d y)
      rw [hd,mul,Bialgebra.comul_mul,m.tensor_mul mul,hd,hd])
  refine { toBialgebra := bial, antipode := s, mul_antipode_rTensor_comul := ?_, mul_antipode_lTensor_comul := ?_ }
  · refine LinearMap.ext fun x => m.injective ?_
    change m.incl (LinearMap.mul' k A (s.rTensor A (d x))) = m.incl (algebraMap k A (e x))
    have ts (t : A ⊗[k] A) : a.incl (s.rTensor A t) = (antipode K).rTensor H (a.incl t) :=
      tensor_map m m m m s _ hs .id .id (fun _ => rfl) t
    rw [m.multiplication mul,ts,hd,mul_antipode_rTensor_comul_apply,Algebra.algebraMap_eq_smul_one (e x),map_smul,unit,← he]
    rw [← IsScalarTower.algebraMap_apply k K H,Algebra.algebraMap_eq_smul_one]
  · refine LinearMap.ext fun x => m.injective ?_
    change m.incl (LinearMap.mul' k A (s.lTensor A (d x))) = m.incl (algebraMap k A (e x))
    have ts (t : A ⊗[k] A) : a.incl (s.lTensor A t) = (antipode K).lTensor H (a.incl t) :=
      tensor_map m m m m .id .id (fun _ => rfl) s _ hs t
    rw [m.multiplication mul,ts,hd,mul_antipode_lTensor_comul_apply,Algebra.algebraMap_eq_smul_one (e x),map_smul,unit,← he]
    rw [← IsScalarTower.algebraMap_apply k K H,Algebra.algebraMap_eq_smul_one]

end CatLib.ScalarDescent.BasisModel
