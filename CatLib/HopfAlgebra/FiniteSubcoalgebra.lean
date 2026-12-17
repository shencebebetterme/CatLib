/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:26:46 +08:00
-/
module

public import CatLib.HopfAlgebra.GrouplikeLines
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The directed system of finite-dimensional subcoalgebras

Each subcoalgebra inherits the coproduct by restriction. The order is the
usual subspace order, with binary join given by subspace sum.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Coalgebra TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

theorem IsSubcoalgebra.sup {U V : Submodule k A} (hU : IsSubcoalgebra U)
    (hV : IsSubcoalgebra V) : IsSubcoalgebra (U ⊔ V) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ (TensorProduct.range_mapIncl_mono le_sup_left le_sup_left (hU u hu))
    (TensorProduct.range_mapIncl_mono le_sup_right le_sup_right (hV v hv))

/-- Finite-dimensional subcoalgebras ordered by inclusion. -/
abbrev FiniteSubcoalgebra (k A : Type*) [Field k] [AddCommGroup A] [Module k A]
    [Coalgebra k A] := {U : Submodule k A // IsSubcoalgebra U ∧ FiniteDimensional k U}

namespace FiniteSubcoalgebra

instance : SemilatticeSup (FiniteSubcoalgebra k A) :=
  Subtype.semilatticeSup fun _ _ h h' =>
    ⟨h.1.sup h'.1, by have := h.2; have := h'.2; infer_instance⟩

instance : OrderBot (FiniteSubcoalgebra k A) where
  bot := ⟨⊥, by intro x hx; rw [show x = 0 from hx, map_zero]; exact Submodule.zero_mem _,
    inferInstance⟩
  bot_le _ := bot_le (α := Submodule k A)

variable (S : FiniteSubcoalgebra k A)
instance finite : FiniteDimensional k S.val := S.property.2

/-- The restriction of Δ to the tensor square of a subcoalgebra. -/
def delta : S.val →ₗ[k] S.val ⊗[k] S.val :=
  let f := TensorProduct.map S.val.subtype S.val.subtype
  let h := TensorProduct.map_injective_of_flat_flat _ _
    S.val.subtype_injective S.val.subtype_injective
  (LinearEquiv.ofInjective f h).symm.toLinearMap.comp
    ((comul (R := k) ∘ₗ S.val.subtype).codRestrict (LinearMap.range f)
      (fun x => S.property.1 x x.property))

lemma delta_spec (x : S.val) :
    TensorProduct.map S.val.subtype S.val.subtype (S.delta x) = comul (R := k) (x : A) := by
  let f := TensorProduct.map S.val.subtype S.val.subtype
  let h := TensorProduct.map_injective_of_flat_flat _ _
    S.val.subtype_injective S.val.subtype_injective
  let z : LinearMap.range f := ⟨comul (R := k) (x : A), S.property.1 x x.property⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective f h).apply_symm_apply z)

lemma delta_comp :
    TensorProduct.map S.val.subtype S.val.subtype ∘ₗ S.delta = comul ∘ₗ S.val.subtype :=
  LinearMap.ext S.delta_spec

set_option maxHeartbeats 600000 in
/-- The restricted coproduct and counit satisfy the coalgebra axioms. -/
instance coalgebra : Coalgebra k S.val where
  comul := S.delta
  counit := counit ∘ₗ S.val.subtype
  coassoc := by
    apply LinearMap.ext
    intro x
    apply TensorProduct.map_injective_of_flat_flat _ _ S.val.subtype_injective
      (TensorProduct.map_injective_of_flat_flat _ _
        S.val.subtype_injective S.val.subtype_injective)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_map_assoc,
      LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, delta_comp, LinearMap.comp_id]
    simpa only [LinearMap.rTensor, LinearMap.lTensor, ← delta_spec S x, TensorProduct.map_map,
      LinearMap.id_comp] using Coalgebra.coassoc_apply (R := k) (x : A)
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    apply TensorProduct.map_injective_of_flat_flat _ _ (show Function.Injective (LinearMap.id : k →ₗ[k] k) from fun _ _ h => h)
      S.val.subtype_injective
    simp only [LinearMap.comp_apply, LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, TensorProduct.mk_apply, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
    simpa only [LinearMap.rTensor, ← delta_spec S x, TensorProduct.map_map, LinearMap.id_comp]
      using Coalgebra.rTensor_counit_comul (R := k) (x : A)
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    apply TensorProduct.map_injective_of_flat_flat _ _ S.val.subtype_injective
      (show Function.Injective (LinearMap.id : k →ₗ[k] k) from fun _ _ h => h)
    simp only [LinearMap.comp_apply, LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, Submodule.subtype_apply]
    simpa only [LinearMap.lTensor, ← delta_spec S x, TensorProduct.map_map, LinearMap.id_comp]
      using Coalgebra.lTensor_counit_comul (R := k) (x : A)

/-- The inclusion of a finite-dimensional subcoalgebra. -/
def subtype : S.val →ₗc[k] A where
  toLinearMap := S.val.subtype
  counit_comp := rfl
  map_comp_comul := S.delta_comp

variable {S} {T : FiniteSubcoalgebra k A}

/-- A transition map of the directed system. -/
def inclusion (h : S ≤ T) : S.val →ₗc[k] T.val where
  toLinearMap := Submodule.inclusion h
  counit_comp := rfl
  map_comp_comul := by
    apply LinearMap.ext
    intro x
    apply TensorProduct.map_injective_of_flat_flat _ _
      T.val.subtype_injective T.val.subtype_injective
    change TensorProduct.map T.val.subtype T.val.subtype
      (TensorProduct.map (Submodule.inclusion h) (Submodule.inclusion h) (S.delta x)) =
      TensorProduct.map T.val.subtype T.val.subtype (T.delta (Submodule.inclusion h x))
    rw [TensorProduct.map_map, delta_spec]
    exact S.delta_spec x

end FiniteSubcoalgebra
end CatLib
