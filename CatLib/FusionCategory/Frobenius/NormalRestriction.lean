/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:39:41 +08:00
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.Artinian.Module

/-! # Clifford restriction for a finite-dimensional semisimple representation

An ambient group element permutes the simple submodules for a normal subgroup.
Their sum therefore has an ambient invariant complement, necessarily zero.
Neither group has to be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (H : Subgroup G) [hn : H.Normal]

local notation "σ" => ρ.comp H.subtype

private def translate (g : G) (P : Subrepresentation σ) : Subrepresentation σ where
  toSubmodule := P.toSubmodule.comap (ρ g)
  apply_mem_toSubmodule h v hv := by
    have e : ρ (g * h.val * g⁻¹) (ρ g v) ∈ P :=
      P.apply_mem_toSubmodule ⟨_,hn.conj_mem _ h.property g⟩ hv
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply] at e
    exact e

private theorem cancel_translate (g : G) (P : Subrepresentation σ) :
    translate ρ H g⁻¹ (translate ρ H g P) = P := by
  apply SetLike.ext
  intro v
  change ρ g (ρ g⁻¹ v) ∈ P ↔ _
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

private def transport (g : G) : Subrepresentation σ ≃o Subrepresentation σ where
  toFun := translate ρ H g
  invFun := translate ρ H g⁻¹
  left_inv := cancel_translate ρ H g
  right_inv P := by simpa only [inv_inv] using cancel_translate ρ H g⁻¹ P
  map_rel_iff' := by
    intro P Q
    constructor
    · intro h v hv
      have e : ρ g (ρ g⁻¹ v) = v := by
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
      rw [← e] at hv ⊢
      exact h (show ρ g⁻¹ v ∈ translate ρ H g P from hv)
    · exact fun h _ hv => h hv

theorem normal_restriction [FiniteDimensional K V] (ss : ρ.IsSemisimpleRepresentation) :
    IsSemisimpleRepresentation (ρ.comp H.subtype) := by
  let R : Representation K H V := ρ.comp H.subtype
  let S := sSup {P : Submodule K[H] R.asModule | IsSimpleModule K[H] P}
  let T : Subrepresentation R := Subrepresentation.ofSubmodule' S
  let L : Subrepresentation ρ := {
    toSubmodule := T.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      let E : Subrepresentation R ≃o Submodule K[H] R.asModule :=
        Subrepresentation.subrepresentationSubmoduleOrderIso
      let f := (E.symm.trans (transport ρ H g)).trans E
      have le : S ≤ f S := by
        apply sSup_le
        intro P hP
        apply f.symm_apply_le.mp
        apply le_sSup
        exact isSimpleModule_iff_isAtom.mpr
          ((f.symm.isAtom_iff P).mpr (isSimpleModule_iff_isAtom.mp hP))
      exact le (show R.asModuleEquiv.symm v ∈ S from hv) }
  obtain ⟨W,hw⟩ := exists_isCompl L
  let U : Subrepresentation R := ⟨W.toSubmodule,fun h => W.apply_mem_toSubmodule h.val⟩
  have art : IsArtinian K[H] R.asModule := isArtinian_of_tower K inferInstance
  have bot : W = ⊥ := by
    rcases eq_bot_or_exists_atom_le U.asSubmodule with h|⟨P,hP,hU⟩
    · apply bot_unique
      intro v hv
      have hm : R.asModuleEquiv.symm v ∈ U.asSubmodule := hv
      rw [h] at hm
      exact hm
    · exfalso
      have hS : P ≤ S := le_sSup (isSimpleModule_iff_isAtom.mpr hP)
      apply hP.1
      apply bot_unique
      intro v hv
      have hh : R.asModuleEquiv v ∈ L ⊓ W := ⟨hS hv,hU hv⟩
      rw [hw.inf_eq_bot] at hh
      exact hh
  have top : L = ⊤ := by simpa only [bot,sup_bot_eq] using hw.sup_eq_top
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule R).mpr
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  apply top_unique
  intro v _
  change R.asModuleEquiv v ∈ L
  rw [top]
  exact Submodule.mem_top

end CatLib.Frobenius.Boundary
