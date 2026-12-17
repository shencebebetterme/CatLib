/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:13:57 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteComodule
public import CatLib.HopfAlgebra.EnvelopingInjectionFiltration

/-! # Detecting a symmetric tensor in a tensor square

In the induction in EGNO 5.10.2 it is enough to test one leg of the
reduced coproduct. This also works for infinite-dimensional subspaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open TensorProduct finiteRational
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem contract_mem {P : Submodule k V} {z : V ⊗[k] V}
    (hz : z ∈ LinearMap.range (mapIncl P P)) (a : V →ₗ[k] k) : contract V a z ∈ P := by
  obtain ⟨u, rfl⟩ := hz
  induction u with
  | tmul x y => rw [mapIncl, map_tmul, contract_tmul]; exact P.smul_mem _ x.property
  | add u v hu hv => rw [map_add, map_add]; exact P.add_mem hu hv

theorem mem_square_of_contract {P : Submodule k V} {z : V ⊗[k] V}
    (hs : TensorProduct.comm k V V z = z) (h : ∀ a : V →ₗ[k] k, contract V a z ∈ P) :
    z ∈ LinearMap.range (mapIncl P P) := by
  obtain ⟨p, hp⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  let r := P.subtype.comp p
  have hr (x : V) (hx : x ∈ P) : r x = x := by
    exact congrArg P.subtype (LinearMap.congr_fun hp (⟨x, hx⟩ : P))
  have h₁ : r.rTensor V z = z := by
    apply contract_ext
    intro a
    rw [contract_rTensor, hr _ (h a)]
  have h₂ : r.lTensor V z = z := by
    change TensorProduct.map LinearMap.id r z = z
    rw [← hs, map_comm]
    exact congrArg (TensorProduct.comm k V V) h₁
  refine ⟨TensorProduct.map p p z, ?_⟩
  rw [mapIncl, map_map]
  change TensorProduct.map r r z = z
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, h₁, h₂]

end CatLib.Cartier
