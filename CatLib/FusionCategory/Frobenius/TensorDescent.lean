/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:55:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorSemisimple
public import CatLib.FusionCategory.Frobenius.DualSemisimple
public import CatLib.FusionCategory.Frobenius.BraidRetract

/-! # Descending semisimplicity from a tensor square

Choose any simple subrepresentation U of V. The map v ↦ (u ↦ u ⊗ v)
embeds V equivariantly in Hom(U,V ⊗ V).
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation Disk.Slots
open scoped Classical TensorProduct MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V}

theorem of_tensor_square (ss : (ρ.tprod ρ).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := by
  have art : IsArtinian ℂ[G] ρ.asModule := isArtinian_of_tower ℂ inferInstance
  rcases eq_bot_or_exists_atom_le (⊤ : Submodule ℂ[G] ρ.asModule) with z|⟨P,hP,_⟩
  · apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
    apply IsSemisimpleModule.of_sSup_simples_eq_top
    exact top_unique (z.le.trans bot_le)
  let E : Subrepresentation ρ ≃o Submodule ℂ[G] ρ.asModule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso
  let U := E.symm P
  have hU : IsAtom U := (E.symm.isAtom_iff _).mpr hP
  let σ := U.toRepresentation
  have simple : σ.IsIrreducible := Constituent.irreducible_of_atom hU
  have split : σ.IsSemisimpleRepresentation := by
    constructor
    intro W
    rcases eq_bot_or_eq_top W with rfl|rfl
    · exact ⟨⊤,isCompl_bot_top⟩
    exact ⟨⊥,isCompl_top_bot⟩
  let e := (Representation.Equiv.dualTensorHom σ (ρ.tprod ρ)).symm
  have h : (σ.linHom (ρ.tprod ρ)).IsSemisimpleRepresentation := by
    refine by_embedding _ _ e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective ?_
      (tensor_semisimple (dual_semisimple split) ss)
    intro g x
    exact DFunLike.congr_fun (e.isIntertwining' g) x
  let f : V →ₗ[ℂ] U.toSubmodule →ₗ[ℂ] V ⊗[ℂ] V :=
    ((TensorProduct.mk ℂ V V).comp U.toSubmodule.subtype).flip
  refine by_embedding _ _ f ?_ ?_ h
  · apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    by_contra ne
    apply hU.1
    apply bot_unique
    intro u hu
    have eq : u ⊗ₜ[ℂ] v = 0 := LinearMap.congr_fun hv ⟨u,hu⟩
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ ne
    have t := congrArg (fun x => TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id φ x)) eq
    apply (Submodule.mem_bot ℂ).mpr
    simpa [hφ] using t
  intro g v
  apply LinearMap.ext
  intro u
  change (u : V) ⊗ₜ[ℂ] ρ g v = TensorProduct.map (ρ g) (ρ g) (ρ g⁻¹ u ⊗ₜ[ℂ] v)
  rw [TensorProduct.map_tmul,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
    Module.End.one_apply]

end CatLib.Frobenius.Boundary
