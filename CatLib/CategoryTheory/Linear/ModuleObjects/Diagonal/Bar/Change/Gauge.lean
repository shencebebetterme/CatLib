/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:09:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Coordinate


/-! # Gauge elements are the actual monoidal natural isomorphisms

The two sides of the monoidal square act by multiplication by tensors.
Equality of these actions is equivalent to the algebraic gauge equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Change
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
open TensorReassociation Twisting

variable (k H) in
def unitsAction : Hˣ ≃* Aut U :=
  (Units.mapEquiv (unaryOperator k H).toMulEquiv).trans (Aut.unitsEndEquivAut U)

theorem unitsAction_app (a : Hˣ) (X : 𝒞) :
    (unitsAction k H a).asIso.hom.app X = (X.ρ a.val).asHom := unaryOperator_app a.val X

theorem external_faithful (p q : T₂) :
    (∀ X Y : 𝒞, ((external X Y).ρ p).asHom = ((external X Y).ρ q).asHom) ↔ p = q := by
  refine ⟨fun e => (binaryOperator k H).injective ?_, by rintro rfl _ _; rfl⟩
  apply End.ext
  apply NatTrans.ext
  funext W
  obtain ⟨X,Y⟩ := W
  rw [binaryOperator_app, binaryOperator_app, e X Y]

variable {x y : (H ⊗[k] H)ˣ} (hx : TwistEquation k x) (hy : TwistEquation k y)

theorem cancelled (a : Hˣ) :
    Δ a.val * x.inv = y.inv * (a.val ⊗ₜ[k] a.val) ↔
      (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val := by
  constructor
  · intro e
    have p := congrArg (fun z => y.val * z * x.val) e
    simpa only [mul_assoc, Units.inv_val, mul_one, ← mul_assoc y.val y.inv,
      Units.val_inv, one_mul] using p.symm
  · intro e
    have p := congrArg (fun z => y.inv * z * x.inv) e
    simpa only [mul_assoc, Units.val_inv, mul_one, ← mul_assoc y.inv y.val,
      Units.inv_val, one_mul] using p.symm

theorem monoidal_iff (a : Hˣ) :
    MonoidalBetween (structureAt x hx) (structureAt y hy) (unitsAction k H a).asIso ↔
      (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val := by
  rw [← intertwines_iff, ← cancelled, ← external_faithful]
  unfold Intertwines
  exact forall_congr' fun X => forall_congr' fun Y => by
    rw [map_mul, map_mul, End.mul_asHom, End.mul_asHom, external_tmul]
    change CategoryTheory.Functor.LaxMonoidal.μ (twisted 𝒱 x hx) X Y ≫
      (unitsAction k H a).asIso.hom.app (X ⊗ Y) =
      ((unitsAction k H a).asIso.hom.app X ⊗ₘ (unitsAction k H a).asIso.hom.app Y) ≫
        CategoryTheory.Functor.LaxMonoidal.μ (twisted 𝒱 y hy) X Y ↔ _
    rw [twisted_μ, twisted_μ, unitsAction_app, unitsAction_app, unitsAction_app]
    rfl

/-- All gauges, before quotienting. -/
def gaugeEquiv :
    {a : Hˣ // (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val} ≃
      {e : twisted 𝒱 x hx ≅ twisted 𝒱 y hy // NatTrans.IsMonoidal e.hom} :=
  Equiv.subtypeEquiv (show Hˣ ≃ (twisted 𝒱 x hx ≅ twisted 𝒱 y hy) from
    (unitsAction k H).toEquiv.trans (show Aut U ≃ (U ≅ U) from
      { toFun := Aut.asIso
        invFun := Aut.of
        left_inv _ := rfl
        right_inv _ := rfl })) (fun a => (monoidal_iff hx hy a).symm)

theorem gaugeEquiv_app (a : Hˣ) (e : (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val) (X : 𝒞) :
    (gaugeEquiv hx hy ⟨a,e⟩).val.hom.app X = (X.ρ a.val).asHom :=
  unitsAction_app a X

end CatLib.ModuleObjects.Diagonal.Bar.Change
