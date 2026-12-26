/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:46:46 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Unique
public import CatLib.CategoryTheory.Monoidal.Centralizer.BalancePower

/-! # The unique unipotent balancing power on the center -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

open CategoryTheory MonoidalCategory BraidingPeriod FiniteModuleRep
local notation "C" => Center (FiniteModuleRep k H)
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor
set_option maxHeartbeats 900000
local notation "Δ" => Bialgebra.comulAlgHom k (B)

def underlying (X : C) : End X →+* Module.End k X.1.V where
  toFun a := a.asHom.f.hom.hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [FiniteDimensional k H] in
theorem underlying_injective (X : C) : Function.Injective (underlying k H X) :=
  fun _ _ h => End.ext (Center.ext _ _ (hom_ext (ModuleCat.hom_ext h)))

theorem pair_delta (X Y : C) (a : B) :
    pairAction k H X Y ((Δ) a) = (a.asHom.app (X ⊗ Y)).hom := by
  let := (QuantumDouble.isFiberFunctor k H).finite
  apply TensorProduct.ext'
  intro x y
  rw [tensorAction_apply_tmul]
  exact FiberEnd.comul_apply k (fiber k H) a x y

theorem balance_iff (n : ℕ) (a : B) (t : ∀ X : C, End X)
    (e : ∀ X, underlying k H X (t X) = (a.asHom.app X).hom) :
    (∀ X Y, (crossing X Y ^ n).asHom ≫ (t (X ⊗ Y)).asHom = (t X).asHom ⊗ₘ (t Y).asHom) ↔
    (Δ) a * monodromy k H ^ n = a ⊗ₜ[k] a := by
  have eq (X Y : C) : ((crossing X Y ^ n).asHom ≫ (t (X ⊗ Y)).asHom =
      (t X).asHom ⊗ₘ (t Y).asHom) ↔
      pairAction k H X Y ((Δ) a * monodromy k H ^ n) = pairAction k H X Y (a ⊗ₜ[k] a) := by
    rw [map_mul,map_pow,pair_delta,← action_crossing,← map_pow (action k H X Y),tensorAction_tmul,
      comparison_obj_ρ,comparison_obj_ρ,← e,← e,← e]
    exact ⟨fun h => congrArg (fun f => underlying k H (X ⊗ Y) (End.of f)) h,
      fun h => congrArg End.asHom ((underlying_injective k H (X ⊗ Y))
        (show underlying k H (X ⊗ Y) (t (X ⊗ Y) * crossing X Y ^ n) =
          underlying k H (X ⊗ Y) (End.of ((t X).asHom ⊗ₘ (t Y).asHom)) from h))⟩
  refine ⟨fun h => ?_, fun h X Y => (eq X Y).mpr (by rw [h])⟩
  let := (QuantumDouble.isFiberFunctor k H).finite
  refine FiberEnd.tensor₂_ext k (fiber k H) fun X Y x y => ?_
  change TensorProduct.map (((comparison k H).obj X).eval x) (((comparison k H).obj Y).eval y) _ =
    TensorProduct.map (((comparison k H).obj X).eval x) (((comparison k H).obj Y).eval y) _
  rw [← tensorAction_apply_tmul, ← tensorAction_apply_tmul, (eq X Y).mp (h X Y)]

theorem nil_iff (a : B) (t : ∀ X : C, End X)
    (e : ∀ X, underlying k H X (t X) = (a.asHom.app X).hom) :
    (∃ m : ℕ, ∀ X, (t X - 1)^m = 0) ↔ IsNilpotent (a - 1) := by
  apply exists_congr
  intro m
  have w (X : C) : underlying k H X ((t X - 1)^m) =
      ((comparison k H).obj X).ρ ((a-1)^m) := by
    rw [map_pow,map_sub,map_one,map_pow,map_sub,map_one,e,comparison_obj_ρ]
  refine ⟨fun h => End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext ?_)),
    fun h X => underlying_injective k H X (by rw [w,h,map_zero,map_zero])⟩
  have z := w X
  rw [h,map_zero] at z
  exact z.symm

variable [CharZero k] {n : ℕ} (d : qexp k H ∣ n)
include d

def drinfeldApp (X : C) : End X := End.of ((comparison k H).preimage
  (show (comparison k H).obj X ⟶ (comparison k H).obj X from
    ⟨((U)^n).asHom.app X, fun a x =>
      DFunLike.congr_fun ((central k H d a).map ((comparison k H).obj X).ρ).eq x⟩))

theorem drinfeldApp_apply (X : C) :
    underlying k H X (drinfeldApp k H d X) = (((U)^n).asHom.app X).hom := by
  unfold drinfeldApp
  exact congrArg (fun f : (comparison k H).obj X ⟶ (comparison k H).obj X => f.hom.hom)
    ((comparison k H).map_preimage _)

def balance : Balance (C) n where
  app := drinfeldApp k H d
  naturality {X Y} f := by
    apply Center.ext
    apply hom_ext
    have w := ((U)^n).asHom.naturality f
    apply ModuleCat.hom_ext
    change underlying k H Y (drinfeldApp k H d Y) ∘ₗ f.f.hom.hom =
      f.f.hom.hom ∘ₗ underlying k H X (drinfeldApp k H d X)
    rw [drinfeldApp_apply,drinfeldApp_apply]
    exact congrArg ModuleCat.Hom.hom w
  tensor := (balance_iff k H n _ _ (drinfeldApp_apply k H d)).mpr
    (monodromy_power k H (drinfeld_delta k H) n)
  unipotent := (nil_iff k H _ _ (drinfeldApp_apply k H d)).mpr ((QuasiExponent.dvd_iff k H n).mp d)

theorem balance_unique (t : Balance (C) n) (X : C) : t.app X = drinfeldApp k H d X := by
  let a : B := End.of {
    app Z := (fiber k H).map (t.app Z).asHom
    naturality := fun _ _ f => by rw [← Functor.map_comp,t.naturality,Functor.map_comp] }
  have e (Z : C) : underlying k H Z (t.app Z) = (a.asHom.app Z).hom := rfl
  have w := unique_solution k H d ((nil_iff k H a t.app e).mp t.unipotent)
    ((balance_iff k H n a t.app e).mp t.tensor)
  apply underlying_injective k H X
  rw [e,w,drinfeldApp_apply]

end CatLib.QuasiExponent
