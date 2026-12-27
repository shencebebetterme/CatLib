/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:25:02 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Action
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Algebra.Tower

/-! # Transporting modules along algebra equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep.Action

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (e : A ≃ₐ[k] B) (V : Type*) [AddCommGroup V] [Module k V] [Module B V]
  [IsScalarTower k B V]

/-- Restriction of a representation along an algebra equivalence. -/
abbrev pullback := Action ((Algebra.lsmul k k V).comp e.toAlgHom)

/-- Transport preserves the underlying vector space. -/
def identify : V ≃ₗ[k] pullback e V :=
  of _

@[simp] theorem smul_identify (a : A) (v : V) :
    a • identify e V v = identify e V (e a • v) := rfl

theorem isSimpleModule_pullback_iff : IsSimpleModule A (pullback e V) ↔ IsSimpleModule B V := by
  have : RingHomSurjective e.toRingEquiv.toRingHom := ⟨e.surjective⟩
  let f : pullback e V →ₛₗ[e.toRingEquiv.toRingHom] V := {
    toFun := (identify e V).symm
    map_add' := map_add _
    map_smul' := fun _ _ => rfl }
  exact f.isSimpleModule_iff_of_bijective (identify e V).symm.bijective

variable (W : Type*) [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

/-- Transporting the target is equivalent to transporting the source in reverse. -/
def equivPullback (f : pullback e.symm W ≃ₗ[B] V) : W ≃ₗ[A] pullback e V :=
  { toFun := fun x => identify e V (f (identify e.symm W x))
    invFun := fun y => (identify e.symm W).symm (f.symm ((identify e V).symm y))
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
    map_add' := fun _ _ => by simp
    map_smul' := fun a x => by
      rw [RingHom.id_apply, smul_identify, ← map_smul, smul_identify, AlgEquiv.symm_apply_apply] }

theorem nonempty_equiv_pullback_iff :
    Nonempty (W ≃ₗ[A] pullback e V) ↔ Nonempty (pullback e.symm W ≃ₗ[B] V) :=
  ⟨fun ⟨f⟩ => ⟨(equivPullback e.symm W V f.symm).symm⟩, fun ⟨f⟩ => ⟨equivPullback e V W f⟩⟩

end CatLib.ModuleRep.Action
