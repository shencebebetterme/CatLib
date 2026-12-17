/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:11:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! # Splitting a subspace preserved by all intertwiners -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Representation
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 650000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V}

/-- The group need not be finite. The endomorphism algebra of a
finite-dimensional semisimple module is semisimple by Wedderburn–Artin. -/
theorem project_commutant (ss : ρ.IsSemisimpleRepresentation)
    (S : Submodule ℂ V) (stable : ∀ f : IntertwiningMap ρ ρ, ∀ v ∈ S, f v ∈ S) :
    ∃ p : Module.End ℂ V, (∀ v ∈ S, p v = 0) ∧ (∀ v, v - p v ∈ S) ∧
      ∀ f : IntertwiningMap ρ ρ, ∀ v, p (f v) = f (p v) := by
  let R := Module.End ℂ[G] ρ.asModule
  let e := IntertwiningMap.equivAlgEnd ρ
  have : Module.Finite ℂ[G] ρ.asModule := Module.Finite.of_restrictScalars_finite ℂ _ _
  have : IsSemisimpleModule ℂ[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ss
  have : IsSemisimpleRing R := IsSemisimpleRing.moduleEnd _ _
  let K : Submodule R ρ.asModule := {
    carrier := {v | ρ.asModuleEquiv v ∈ S}
    zero_mem' := S.zero_mem
    add_mem' := fun h k => S.add_mem h k
    smul_mem' := fun f _ h => stable (e.symm f) _ h }
  obtain ⟨L,hL⟩ := exists_isCompl K
  let q := L.subtype ∘ₗ L.projectionOnto K hL.symm
  let p : Module.End ℂ V := {
    toFun v := q (ρ.asModuleEquiv.symm v)
    map_add' := fun x y => map_add q (ρ.asModuleEquiv.symm x) (ρ.asModuleEquiv.symm y)
    map_smul' := fun x v => map_smul q (e (x • 1)) (ρ.asModuleEquiv.symm v) }
  refine ⟨p,?_,?_,fun f v => map_smul q (e f) (ρ.asModuleEquiv.symm v)⟩
  · intro v hv
    exact congrArg Subtype.val
      (Submodule.projectionOnto_apply_right hL.symm ⟨ρ.asModuleEquiv.symm v,hv⟩)
  · intro v
    exact L.sub_projection_mem hL.symm (ρ.asModuleEquiv.symm v)

end CatLib.Frobenius.Constituent
