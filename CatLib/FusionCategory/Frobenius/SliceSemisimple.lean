/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:17:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommutantProjection
public import CatLib.FusionCategory.Frobenius.TreeSlices

/-! # Semisimplicity on a factor of a boundary product

The socle for a single factor is preserved by every commuting
automorphism. A complement for the product action would have to
contain another simple module for that factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 650000

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

theorem factor_semisimple (ss : ρ.IsSemisimpleRepresentation) (i : H →* G)
    (factor : ∀ g, ∃ h a, g = i h * a ∧ ∀ k, Commute a (i k)) :
    IsSemisimpleRepresentation (ρ.comp i) := by
  let σ : Representation ℂ H V := ρ.comp i
  let S := sSup {P : Submodule ℂ[H] σ.asModule | IsSimpleModule ℂ[H] P}
  let T : Subrepresentation σ := Subrepresentation.ofSubmodule' S
  have stable (a : G) (ha : ∀ k, Commute a (i k)) (v : V) (hv : v ∈ T) : ρ a v ∈ T := by
    have hi (k : H) (x : V) : ρ a (σ k x) = σ k (ρ a x) := by
      change ρ a (ρ (i k) x) = ρ (i k) (ρ a x)
      rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,(ha k).eq]
    let u := (ρ a).intertwiningMap_of_isIntertwiningMap σ σ hi
    let f := IntertwiningMap.equivLinearMapAsModule σ σ u
    have inj : Function.Injective f := by
      intro x y h
      have eq : ρ a (σ.asModuleEquiv x) = ρ a (σ.asModuleEquiv y) := h
      have h' := congrArg (ρ a⁻¹) eq
      rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,inv_mul_cancel,
        map_one,Module.End.one_apply,Module.End.one_apply] at h'
      exact σ.asModuleEquiv.injective h'
    have le : S ≤ S.comap f := by
      apply sSup_le
      intro P hP
      apply Submodule.map_le_iff_le_comap.mp
      exact le_sSup ((Submodule.equivMapOfInjective f inj P).isSimpleModule_iff.mp hP)
    exact le (show σ.asModuleEquiv.symm v ∈ S from hv)
  let L : Subrepresentation ρ := {
    toSubmodule := T.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨h,a,rfl,ha⟩ := factor g
      rw [map_mul,Module.End.mul_apply]
      exact T.apply_mem_toSubmodule h (stable a ha v hv) }
  obtain ⟨W,hw⟩ := exists_isCompl L
  let U : Subrepresentation σ :=
    ⟨W.toSubmodule,fun g => W.apply_mem_toSubmodule (i g)⟩
  have art : IsArtinian ℂ[H] σ.asModule := isArtinian_of_tower ℂ inferInstance
  have bot : W = ⊥ := by
    rcases eq_bot_or_exists_atom_le U.asSubmodule with h|⟨P,hP,hU⟩
    · apply bot_unique
      intro v hv
      have hm : σ.asModuleEquiv.symm v ∈ U.asSubmodule := hv
      rw [h] at hm
      exact hm
    · exfalso
      have hS : P ≤ S := le_sSup (isSimpleModule_iff_isAtom.mpr hP)
      apply hP.1
      apply bot_unique
      intro v hv
      have hh : σ.asModuleEquiv v ∈ L ⊓ W := ⟨hS hv,hU hv⟩
      rw [hw.inf_eq_bot] at hh
      exact hh
  have top : L = ⊤ := by simpa only [bot,sup_bot_eq] using hw.sup_eq_top
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mpr
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  apply top_unique
  intro v _
  change σ.asModuleEquiv v ∈ L
  rw [top]
  exact Submodule.mem_top

variable {Γ : ℕ → Type} [∀ m, Group (Γ m)] {n : ℕ}
    {D : Clutching Γ} {base : Γ n →* G} {A : Rep.{0} ℂ G} [FiniteDimensional ℂ A]

theorem Detects.slice_semisimple (d : Detects D base A)
    (ss : (pull A base).ρ.IsSemisimpleRepresentation)
    {s : ℕ} {f : Γ s →* G} (h : Slice D base f) :
    (pull A f).ρ.IsSemisimpleRepresentation := by
  cases h with
  | root => exact ss
  | left t h =>
    exact factor_semisimple (d.products t h) (MonoidHom.inl _ _)
      (fun (x,y) => ⟨x,(1,y),by simp,fun k => by simp [Commute,SemiconjBy]⟩)
  | right t h =>
    exact factor_semisimple (d.products t h) (MonoidHom.inr _ _)
      (fun (x,y) => ⟨y,(x,1),by simp,fun k => by simp [Commute,SemiconjBy]⟩)

end CatLib.Frobenius.Boundary
