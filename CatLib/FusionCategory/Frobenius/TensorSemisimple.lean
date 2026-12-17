/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:41:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import CatLib.RepresentationTheory.ChevalleyGroup

/-! # Tensoring two completely reducible braid representations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
open scoped TensorProduct MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 700000

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

abbrev Atom (ρ : Representation ℂ G V) := {U : Subrepresentation ρ // IsAtom U}

theorem atoms_span (ss : ρ.IsSemisimpleRepresentation) (P : Submodule ℂ V)
    (h : ∀ U : Atom ρ, U.val.toSubmodule ≤ P) : P = ⊤ := by
  let L : Subrepresentation ρ := {
    toSubmodule := ⨅ g, P.comap (ρ g)
    apply_mem_toSubmodule := by
      intro g x hx
      simp only [Submodule.mem_iInf,Submodule.mem_comap] at hx ⊢
      intro a
      rw [← Module.End.mul_apply,← map_mul]
      exact hx _ }
  have top : L.asSubmodule = ⊤ := by
    have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp ss
    apply top_unique
    rw [← IsSemisimpleModule.sSup_simples_eq_top ℂ[G] ρ.asModule]
    apply sSup_le
    intro Q hQ
    let E : Subrepresentation ρ ≃o Submodule ℂ[G] ρ.asModule :=
      Subrepresentation.subrepresentationSubmoduleOrderIso
    let U : Atom ρ := ⟨E.symm Q,(E.symm.isAtom_iff _).mpr (isSimpleModule_iff_isAtom.mp hQ)⟩
    intro x hx
    change ρ.asModuleEquiv x ∈ ⨅ g, P.comap (ρ g)
    rw [Submodule.mem_iInf]
    exact fun g => h U (U.val.apply_mem_toSubmodule g hx)
  apply top_unique
  intro x _
  have hx : ρ.asModuleEquiv.symm x ∈ L.asSubmodule := by rw [top]; trivial
  change x ∈ ⨅ g, P.comap (ρ g) at hx
  simpa only [Submodule.mem_comap,map_one,Module.End.one_apply] using
    ((Submodule.mem_iInf _).mp hx 1)

def atomInclusion (U : Atom ρ) : IntertwiningMap U.val.toRepresentation ρ :=
  U.val.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)

theorem tensor_semisimple [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (s : ρ.IsSemisimpleRepresentation) (t : σ.IsSemisimpleRepresentation) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  let f (p : Atom ρ × Atom σ) := IntertwiningMap.equivLinearMapAsModule _ _
    ((atomInclusion p.1).tensor (atomInclusion p.2))
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun p => LinearMap.range (f p)) ?_ ?_
  · rintro ⟨U,L⟩
    let := Constituent.irreducible_of_atom U.property
    let := Constituent.irreducible_of_atom L.property
    have ss := RepresentationTheory.chevalley_group U.val.toRepresentation L.val.toRepresentation
    have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp ss
    exact IsSemisimpleModule.range (R := ℂ[G])
      (M := (U.val.toRepresentation.tprod L.val.toRepresentation).asModule)
      (N := (ρ.tprod σ).asModule) (f (U,L))
  · let A := ⨆ p, LinearMap.range (f p)
    let B := (Subrepresentation.ofSubmodule' A).toSubmodule
    have pure (v : V) (w : W) : v ⊗ₜ[ℂ] w ∈ B := by
      suffices B.comap ((TensorProduct.mk ℂ V W).flip w) = ⊤ from
        show v ∈ B.comap ((TensorProduct.mk ℂ V W).flip w) by rw [this]; trivial
      apply atoms_span s
      intro U x hx
      suffices B.comap (TensorProduct.mk ℂ V W x) = ⊤ from
        show w ∈ B.comap (TensorProduct.mk ℂ V W x) by rw [this]; trivial
      apply atoms_span t
      intro L y hy
      apply (le_iSup (fun p => LinearMap.range (f p)) (U,L))
      let R := U.val.toRepresentation.tprod L.val.toRepresentation
      refine ⟨R.asModuleEquiv.symm
        ((⟨x,hx⟩ : U.val.toSubmodule) ⊗ₜ[ℂ] (⟨y,hy⟩ : L.val.toSubmodule)),?_⟩
      exact TensorProduct.map_tmul U.val.toSubmodule.subtype L.val.toSubmodule.subtype _ _
    apply top_unique
    intro z _
    change (ρ.tprod σ).asModuleEquiv z ∈ B
    exact TensorProduct.inductionOn (motive := fun x => x ∈ B) _ pure
      (fun _ _ hx hy => B.add_mem hx hy)

end CatLib.Frobenius.Boundary
