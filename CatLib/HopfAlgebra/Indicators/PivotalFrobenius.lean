/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:16:38 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Indicators.PivotalFree
public import CatLib.TensorCategory.Pivotal.Cover.AdjointDuals
public import CatLib.TensorCategory.RelativeModular.Dominant
public import CatLib.FusionCategory.Indicators.AdjointTransport

/-! # The Frobenius obstruction for the pivotal fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.PivotalFree
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open Frobenius.PivotalTransport HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "V" => FiniteModuleRep k k
local notation "C" => FiniteModuleRep k H
local notation "U" => restrict k (Algebra.ofId k H)
local notation "L" => Sigma.snd (FreeAdjunction.adjunction k H)
local notation "S" => antipode k (A := H)


open Radford RelativeModular
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

omit [FiniteDimensional k H] in
theorem dominant : IsDominant (U) := by
  intro X
  let Y := (restrict k (Bialgebra.counitAlgHom k H)).obj X
  let e : X ≅ (U).obj Y := FiniteModuleRep.isoMk (Iso.refl X.V) (fun a x => by
    rw [FreeAdjunction.scalar,FreeAdjunction.scalar]
    rfl)
  exact ⟨Y,X,e.hom,𝟙 X,inferInstance,inferInstance⟩

private theorem line {X : FiniteModuleRep k k} (h : IsTensorInvertible X) :
    Module.finrank k X.V = 1 := by
  obtain ⟨Y,⟨e⟩,_⟩ := h
  have t : Module.finrank k (X.V ⊗[k] Y.V) = Module.finrank k k :=
    ((FiniteModuleRep.forget k k).mapIso e).toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct,Module.finrank_self] at t
  exact Nat.eq_one_of_mul_eq_one_right t

variable (k H) in
theorem ordinary : Frobenius (U) := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k k)
  let := (L).isRightAdjoint
  let := (TensorFunctor.rightFromLeft (L)).2.isLeftAdjoint
  rw [dominant_frobenius k _ dominant]
  have h := (modular_invertible k (C)).map (U)
  let e := LinearEquiv.ofFinrankEq _ _ ((line h).trans (line (modular_invertible k (V))).symm)
  exact ⟨FiniteModuleRep.isoMk e.toModuleIso (fun a x => by
    rw [FreeAdjunction.scalar,FreeAdjunction.scalar,map_smul])⟩

variable (k H) in
def rightIso {J : FiniteModuleRep k k ⥤ FiniteModuleRep k H} (b : (U) ⊣ J) :
    PivotalPair.dual (Regular.pair k H) ≅ coinduce b (𝟙_ (PivotalPair (V))) :=
  (CatLib.dualIso (regularIso k H)).symm ≪≫ adjointUnitDual (L) b

variable (k H) in
theorem formula {J : FiniteModuleRep k k ⥤ FiniteModuleRep k H} (b : (U) ⊣ J) (n : ℤ) :
    kmn k H n = PivotalPair.indicator k (coinduce b (𝟙_ (PivotalPair (V)))) n 1 := by
  rw [Regular.indicator_eq,indicator_iso k (rightIso k H b)]

variable (k H) in
theorem necessary (h : Frobenius (PivotalPair.map (U))) : kmn k H (-1) = 1 := by
  obtain ⟨G,⟨l⟩,⟨r⟩⟩ := h
  obtain ⟨J,b⟩ := TensorFunctor.rightFromLeft (L)
  let e := Adjunction.leftAdjointUniq (lifted k H).2 l
  let f := Adjunction.rightAdjointUniq r (liftRight b).2
  apply (Regular.self_dual_iff k H).mp
  exact ⟨regularIso k H ≪≫ e.app _ ≪≫ f.app _ ≪≫ (rightIso k H b).symm⟩

end CatLib.HopfIndicator.PivotalFree
