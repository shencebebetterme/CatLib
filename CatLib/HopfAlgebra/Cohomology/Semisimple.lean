/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:32:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Algebra
public import CatLib.HopfAlgebra.Maschke
public import CatLib.HopfAlgebra.AntipodeInvolutive
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Finite cohomology of semisimple bialgebras

Positive-degree self-extensions of a projective vanish. For finite
cocommutative Hopf algebras the involutivity criterion of Larson and
Radford applies whenever the dimension is nonzero in the ground field.
This includes the characteristic-zero case of quantum-topology R1535.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace YonedaAlgebra
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [HasExt C] [Linear k C]

/-- For a projective object with finite endomorphism space the entire
Yoneda algebra is finite dimensional. -/
theorem finite_of_projective (X : C) [Projective X] [FiniteDimensional k (X ⟶ X)] :
    FiniteDimensional k (YonedaAlgebra X) := by
  let e : (X ⟶ X) →ₗ[k] YonedaAlgebra X :=
    { toFun f := of 0 (Ext.mk₀ f)
      map_add' := by intros; rw [Ext.mk₀_add, map_add]
      map_smul' := by intros; rw [Ext.mk₀_smul, of_smul, RingHom.id_apply] }
  apply Module.Finite.of_surjective e
  intro y
  induction y using YonedaAlgebra.induction_on with
  | zero => exact ⟨0, map_zero e⟩
  | of' n f =>
    cases n with
    | zero =>
      obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective X X).surjective f
      exact ⟨f,rfl⟩
    | succ n =>
      rw [f.eq_zero_of_projective, map_zero]
      exact ⟨0, map_zero e⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b, map_add e a b⟩
end YonedaAlgebra

namespace HopfCohomology
open scoped ModuleCat
universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Small.{u} H]

omit [Small.{u} H] in
theorem finite_hom [Algebra k H] (M N : ModuleCat.{u} H)
    [FiniteDimensional k M] [FiniteDimensional k N] : FiniteDimensional k (M ⟶ N) := by
  let e : (M ⟶ N) →ₗ[k] (M →ₗ[k] N) :=
    { toFun f := f.hom.restrictScalars k
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective e
  exact fun f g eq => ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun eq x)

theorem of_semisimple [Bialgebra k H] [IsSemisimpleRing H] : FiniteGeneration k H := by
  have fin (M : ModuleCat.{u} H) [FiniteDimensional k M] : FiniteDimensional k (YonedaAlgebra M) := by
    let := Module.projective_of_isSemisimpleRing H M
    let := finite_hom k H M M
    exact YonedaAlgebra.finite_of_projective k M
  constructor
  · let u := Functor.Monoidal.εIso (ModuleRep.Diagonal.forget k H)
    let : FiniteDimensional k (trivial k H) :=
      Module.Finite.equiv u.toLinearEquiv
    let := fin (trivial k H)
    exact Module.Finite.finiteType _
  · intro M h
    let := fin M
    let b := Module.finBasis k (YonedaAlgebra M)
    refine ⟨_, b, fun x => ⟨fun i => algebraMap k _ (b.repr x i), ?_⟩⟩
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul]
    exact (b.sum_repr x).symm

omit [Small.{u} H] in
theorem semisimple_of_cocomm [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H]
    (hd : (Module.finrank k H : k) ≠ 0) : IsSemisimpleRing H := by
  have s : ∀ x : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x := by
    intro x
    simpa [pow_two] using LinearMap.congr_fun (antipode_sq_of_cocomm k H) x
  exact Hopf.isSemisimpleRing_of_involutive (k := k) s hd

theorem of_cocomm [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H]
    (hd : (Module.finrank k H : k) ≠ 0) : FiniteGeneration k H := by
  let := semisimple_of_cocomm k H hd
  exact of_semisimple k H

theorem of_cocomm_charZero [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H]
    [CharZero k] : FiniteGeneration k H :=
  have : Nontrivial H := Bialgebra.nontrivial k
  of_cocomm k H (Nat.cast_ne_zero.mpr (Module.finrank_pos.ne'))

end HopfCohomology
end CatLib
