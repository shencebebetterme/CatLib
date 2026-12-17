/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:51:21 +08:00
-/
module

public import CatLib.LieTheory.LieSocle
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.Projection

/-! # Descending complete reducibility of Lie modules

A linear retraction from the extension field to the base sends the
coefficients of an equivariant projection to an equivariant projection
over the base. Neither finiteness nor separability of the extension is needed.
-/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra.ExtendScalars
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k K L V : Type*) [Field k] [Field K] [Algebra k K]
    [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]

omit [LieAlgebra k L] [LieModule k L V] in
/-- The projection onto a Lie submodule along an invariant complement is equivariant. -/
theorem projection_lie {U W : LieSubmodule k L V} (hc : IsCompl U W) (x : L) (v : V) :
    let P := U.toSubmodule.projection W.toSubmodule (LieSubmodule.isCompl_toSubmodule.mpr hc)
    P ⁅x,v⁆ = ⁅x,P v⁆ := by
  have h := LieSubmodule.isCompl_toSubmodule.mpr hc
  obtain ⟨u,hu,w,hw,eq⟩ := (LieSubmodule.mem_sup U W v).mp
    (by rw [hc.sup_eq_top]; exact LieSubmodule.mem_top _)
  dsimp only
  rw [← eq,lie_add,map_add,map_add,Submodule.projection_apply_of_mem_left h (U.lie_mem hu),
    Submodule.projection_apply_of_mem_right h (W.lie_mem hw),
    Submodule.projection_apply_of_mem_left h hu,Submodule.projection_apply_of_mem_right h hw,
    add_zero,add_zero]

/-- Complete reducibility descends along any extension of fields. -/
theorem completelyReducible_of_baseChange
    [ComplementedLattice (LieSubmodule K (K ⊗[k] L) (K ⊗[k] V))] :
    ComplementedLattice (LieSubmodule k L V) := by
  obtain ⟨s,hs⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have one : s 1 = 1 := by simpa using LinearMap.congr_fun hs 1
  let d : K ⊗[k] V →ₗ[k] V := (TensorProduct.lid k V).toLinearMap.comp (s.rTensor V)
  have dt (a : K) (v : V) : d (a ⊗ₜ[k] v) = s a • v := rfl
  have comm (x : L) (v : K ⊗[k] V) : d ⁅(1 : K) ⊗ₜ[k] x, v⁆ = ⁅x,d v⁆ := by
    induction v using TensorProduct.inductionOn with
    | add u v hu hv => rw [lie_add,map_add,map_add,hu,hv,lie_add]
    | tmul a v => rw [bracket_tmul,one_mul,dt,dt,lie_smul]
  constructor
  intro U
  let T := U.baseChange K
  obtain ⟨W,hW⟩ := exists_isCompl T
  have hc := LieSubmodule.isCompl_toSubmodule.mpr hW
  let P := T.toSubmodule.projection W.toSubmodule hc
  have mem (t : K ⊗[k] V) (ht : t ∈ T) : d t ∈ U := by
    obtain ⟨z,rfl⟩ := (show t ∈ LinearMap.range (U.toSubmodule.subtype.baseChange K) from ht)
    clear ht
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,map_add]; exact U.toSubmodule.add_mem hu hv
    | tmul a u => rw [LinearMap.baseChange_tmul,dt]; exact U.toSubmodule.smul_mem _ u.property
  let i := TensorProduct.mk k K V 1
  let p := d.comp ((P.restrictScalars k).comp i)
  have p_mem (v : V) : p v ∈ U := mem _ (Submodule.projection_apply_mem hc _)
  have id (v : U) : p v = (v : V) := by
    change d (P ((1 : K) ⊗ₜ[k] (v : V))) = _
    rw [show P _ = _ from Submodule.projection_apply_of_mem_left hc
      (LieSubmodule.tmul_mem_baseChange_of_mem 1 v.property),dt,one,one_smul]
  let N : LieSubmodule k L V :=
    { toSubmodule := LinearMap.ker p
      lie_mem := by
        intro x v hv
        change d (P ((1 : K) ⊗ₜ[k] v)) = 0 at hv
        change d (P ((1 : K) ⊗ₜ[k] ⁅x,v⁆)) = 0
        have eq := projection_lie K (K ⊗[k] L) (K ⊗[k] V) hW
          ((1 : K) ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] v)
        change P (_ : K ⊗[k] V) = ⁅_,P _⁆ at eq
        rw [bracket_tmul,one_mul] at eq
        rw [eq,comm,hv,lie_zero] }
  let r := p.codRestrict U.toSubmodule p_mem
  have e : LinearMap.ker r = LinearMap.ker p := by
    ext v
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  refine ⟨N,LieSubmodule.isCompl_toSubmodule.mp ?_⟩
  change IsCompl U.toSubmodule (LinearMap.ker p)
  rw [← e]
  exact LinearMap.isCompl_of_proj (p := U.toSubmodule) (f := r) fun v => Subtype.ext (id v)

end CatLib.LieTheory
