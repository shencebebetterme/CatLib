/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:34:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RepresentationTheory.Basic

/-! # Passing semisimplicity to the dual representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
set_option backward.isDefEq.respectTransparency false

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

theorem dual_semisimple (ss : ρ.IsSemisimpleRepresentation) :
    ρ.dual.IsSemisimpleRepresentation := by
  constructor
  intro U
  let N : Subrepresentation ρ := ⟨U.toSubmodule.dualCoannihilator,by
    intro g y hy
    rw [Submodule.mem_dualCoannihilator] at hy ⊢
    intro x hx
    have h := hy _ (U.apply_mem_toSubmodule g⁻¹ hx)
    change x (ρ g⁻¹⁻¹ y) = 0 at h
    rwa [inv_inv] at h⟩
  obtain ⟨P,hp⟩ := exists_isCompl N
  have hc : IsCompl U.toSubmodule.dualCoannihilator P.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hp.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hp.sup_eq_top)⟩
  let W : Subrepresentation ρ.dual := ⟨P.toSubmodule.dualAnnihilator,by
    intro g x hx
    rw [Submodule.mem_dualAnnihilator] at hx ⊢
    exact fun y hy => hx _ (P.apply_mem_toSubmodule g⁻¹ hy)⟩
  have h := Subspace.isCompl_dualAnnihilator hc
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at h
  exact ⟨W,disjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.sup_eq_top)⟩

end CatLib.Frobenius.Boundary
