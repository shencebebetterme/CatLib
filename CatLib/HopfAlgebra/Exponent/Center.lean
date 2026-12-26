/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:06:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Monodromy
public import CatLib.CategoryTheory.Monoidal.Centralizer.Period

/-! # Detecting the Hopf exponent on the braided center -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory BraidingPeriod FiniteModuleRep

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H

local notation "C" => Center (FiniteModuleRep k H)
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor

def action (X Y : C) : End (X ⊗ Y) →+* Module.End k (X.1.V ⊗[k] Y.1.V) where
  toFun a := a.asHom.f.hom.hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [FiniteDimensional k H] in
theorem action_injective (X Y : C) : Function.Injective (action k H X Y) :=
  fun _ _ h => End.ext (Center.ext _ _ (hom_ext (ModuleCat.hom_ext h)))

theorem flip_action (X Y : C) (v : B ⊗[k] B) (t : X.1.V ⊗[k] Y.1.V) :
    pairAction k H X Y (Algebra.TensorProduct.comm k (B) (B) v) t =
      TensorProduct.comm k Y.1.V X.1.V
        (pairAction k H Y X v (TensorProduct.comm k X.1.V Y.1.V t)) := by
  induction v with
  | tmul a b =>
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem action_crossing (X Y : C) :
    action k H X Y (crossing X Y) = pairAction k H X Y (monodromy k H) := by
  have eq (Z W : C) : (β_ Z W).inv.f = (Z.2.β W.1).inv :=
    congrArg Iso.inv (show (Center.forget _).mapIso (β_ Z W) = Z.2.β W.1 from Iso.ext rfl)
  apply LinearMap.ext
  intro t
  change (β_ X Y).inv.f.hom.hom ((β_ Y X).inv.f.hom.hom t) =
    pairAction k H X Y (Algebra.TensorProduct.comm k (B) (B) (universalR k H).val *
      (universalR k H).val) t
  rw [map_mul, Module.End.mul_apply, flip_action, universalR_apply, universalR_apply, eq, eq]
  rfl

private theorem polynomial {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* T) (g : S →+* T) {x : R} {y : S} (e : f x = g y) (n m : ℕ) :
    f ((x^n - 1)^m) = g ((y^n - 1)^m) := by
  simp only [map_pow, map_sub, map_one, e]

theorem center_test (n m : ℕ) :
    Holds (C) n m ↔ (monodromy k H ^ n - 1)^m = 0 := by
  have e (X Y : C) : action k H X Y ((crossing X Y ^ n - 1)^m) =
      pairAction k H X Y ((monodromy k H ^ n - 1)^m) :=
    polynomial (action k H X Y) (pairAction k H X Y).toRingHom (action_crossing k H X Y) n m
  constructor
  · intro h
    let := (QuantumDouble.isFiberFunctor k H).finite
    refine FiberEnd.tensor₂_ext k (fiber k H) fun X Y x y => ?_
    have w := e X Y
    rw [h, map_zero] at w
    change TensorProduct.map (((comparison k H).obj X).eval x) (((comparison k H).obj Y).eval y) _ =
      TensorProduct.map (((comparison k H).obj X).eval x) (((comparison k H).obj Y).eval y) _
    rw [← tensorAction_apply_tmul, ← tensorAction_apply_tmul, map_zero]
    exact DFunLike.congr_fun w.symm _
  · intro h X Y
    apply action_injective k H X Y
    rw [e, h, map_zero, map_zero]

theorem center_period (n : ℕ) : Holds (C) n 1 ↔ exponent k H ∣ n := by
  rw [center_test, pow_one, sub_eq_zero, monodromy_iff]

variable {H} {A : Type u} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    (F : FiniteModuleRep k H ⥤ FiniteModuleRep k A) [F.Monoidal] [F.IsEquivalence]

include F in
theorem tensor_invariant (n m : ℕ) :
    (monodromy k H ^ n - 1)^m = 0 ↔ (monodromy k A ^ n - 1)^m = 0 := by
  rw [← center_test, ← center_test, center_iff F]

include F in
theorem exponent_invariant : exponent k H = exponent k A := by
  have e (n : ℕ) : exponent k H ∣ n ↔ exponent k A ∣ n := by
    rw [← center_period, ← center_period, center_iff F]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

end CatLib.HopfExponent
