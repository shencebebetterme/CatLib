/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:32:35 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Tensor
public import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! # Tensor products of representations of a quasi-bialgebra

As for bialgebras, the tensor product uses the coproduct and the unit uses
the counit. Both maps are algebra homomorphisms, so these are representations
without any coassociativity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H)

set_option backward.isDefEq.respectTransparency false

variable (X Y : FiniteModuleRep k H)

/-- EGNO §5.12. The coproduct equips the ordinary tensor product of vector spaces
with a left `H`-action. -/
def tensor : FiniteModuleRep k H where
  V := X.V ⊗ Y.V
  finite := inferInstanceAs (FiniteDimensional k (X.V ⊗[k] Y.V))
  ρ := (X.tensorAction Y).comp Q.delta

@[simp] theorem tensor_V : (Q.tensor X Y).V = X.V ⊗ Y.V := rfl

theorem tensor_ρ (a : H) :
    (Q.tensor X Y).ρ a = X.tensorAction Y (Q.delta a) := rfl

theorem tensor_ρ_apply_tmul (a : H) (x : X.V) (y : Y.V) :
    (Q.tensor X Y).ρ a (x ⊗ₜ[k] y) =
      TensorProduct.map (X.eval x) (Y.eval y) (Q.delta a) :=
  FiniteModuleRep.tensorAction_apply_tmul X Y _ x y

theorem eval_tensor (x : X.V) (y : Y.V) :
    (Q.tensor X Y).eval (x ⊗ₜ[k] y) =
      TensorProduct.map (X.eval x) (Y.eval y) ∘ₗ Q.delta.toLinearMap :=
  LinearMap.ext fun a => Q.tensor_ρ_apply_tmul X Y a x y

/-- The unit representation is the ground field with action through the counit. -/
def unit : FiniteModuleRep k H where
  V := ModuleCat.of k k
  finite := inferInstanceAs (FiniteDimensional k k)
  ρ := (Algebra.ofId k (Module.End k k)).comp Q.counit

@[simp] theorem unit_ρ_apply (a : H) (x : k) :
    Q.unit.ρ a x = Q.counit a * x := rfl

theorem eval_unit (r : k) :
    Q.unit.eval r = (LinearMap.mulRight k r) ∘ₗ Q.counit.toLinearMap := rfl

variable {X Y} {X' Y' : FiniteModuleRep k H}

/-- Tensor products of intertwiners again intertwine the actions. -/
def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') : Q.tensor X Y ⟶ Q.tensor X' Y' where
  hom := f.hom ⊗ₘ g.hom
  comm a t := by
    change TensorProduct.map f.hom.hom g.hom.hom ((Q.tensor X Y).ρ a t) =
      (Q.tensor X' Y').ρ a (TensorProduct.map f.hom.hom g.hom.hom t)
    let p := TensorProduct.map f.hom.hom g.hom.hom
    suffices eq : p ∘ₗ (Q.tensor X Y).ρ a = (Q.tensor X' Y').ρ a ∘ₗ p from
      LinearMap.congr_fun eq t
    refine TensorProduct.ext' fun x y => ?_
    change p ((Q.tensor X Y).ρ a (x ⊗ₜ[k] y)) = (Q.tensor X' Y').ρ a (p (x ⊗ₜ[k] y))
    unfold p
    rw [tensor_ρ_apply_tmul, TensorProduct.map_tmul, tensor_ρ_apply_tmul, TensorProduct.map_map,
      FiniteModuleRep.eval_map, FiniteModuleRep.eval_map]

@[simp] theorem tensorMap_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (Q.tensorMap f g).hom = f.hom ⊗ₘ g.hom := rfl

variable (X)

/-- The left counit equation before identifying the tensor product with the ground field. -/
theorem counit_left_tensor (a : H) :
    Q.counit.toLinearMap.rTensor H (Q.delta a) = (1 : k) ⊗ₜ[k] a :=
  (TensorProduct.lid k H).injective <| (Q.counit_left a).trans (one_smul k a).symm

/-- The right counit equation before identifying the tensor product with the ground field. -/
theorem counit_right_tensor (a : H) :
    Q.counit.toLinearMap.lTensor H (Q.delta a) = a ⊗ₜ[k] (1 : k) :=
  (TensorProduct.rid k H).injective <| (Q.counit_right a).trans (one_smul k a).symm

/-- The left counit law makes the left unitor linear over the quasi-bialgebra. -/
theorem leftUnitor_comm (a : H) (t : k ⊗[k] X.V) :
    TensorProduct.lid k X.V ((Q.tensor Q.unit X).ρ a t) =
      X.ρ a (TensorProduct.lid k X.V t) := by
  let l := (TensorProduct.lid k X.V).toLinearMap
  suffices h : l ∘ₗ (Q.tensor Q.unit X).ρ a = X.ρ a ∘ₗ l from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun (r : k) x => ?_
  change TensorProduct.lid k X.V ((Q.tensor Q.unit X).ρ a (r ⊗ₜ[k] x)) =
    X.ρ a (r • x)
  have h := Q.tensor_ρ_apply_tmul Q.unit X a r x
  rw [eval_unit, ← LinearMap.map_rTensor, Q.counit_left_tensor, TensorProduct.map_tmul] at h
  refine (congrArg (TensorProduct.lid k X.V) h).trans ?_
  rw [TensorProduct.lid_tmul, map_smul]
  exact congrArg (fun c : k => c • X.ρ a x) (one_mul r)

/-- The right counit law makes the right unitor linear over the quasi-bialgebra. -/
theorem rightUnitor_comm (a : H) (t : X.V ⊗[k] k) :
    TensorProduct.rid k X.V ((Q.tensor X Q.unit).ρ a t) =
      X.ρ a (TensorProduct.rid k X.V t) := by
  let r := (TensorProduct.rid k X.V).toLinearMap
  suffices h : r ∘ₗ (Q.tensor X Q.unit).ρ a = X.ρ a ∘ₗ r from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun x (c : k) => ?_
  change TensorProduct.rid k X.V ((Q.tensor X Q.unit).ρ a (x ⊗ₜ[k] c)) =
    X.ρ a (c • x)
  have h := Q.tensor_ρ_apply_tmul X Q.unit a x c
  rw [eval_unit, ← LinearMap.map_lTensor, Q.counit_right_tensor, TensorProduct.map_tmul] at h
  refine (congrArg (TensorProduct.rid k X.V) h).trans ?_
  rw [TensorProduct.rid_tmul, map_smul]
  exact congrArg (fun r : k => r • X.ρ a x) (one_mul c)

/-- The usual left unitor on a representation. -/
def leftUnitorIso : Q.tensor Q.unit X ≅ X :=
  FiniteModuleRep.isoMk (λ_ X.V) (leftUnitor_comm Q X)

/-- The usual right unitor on a representation. -/
def rightUnitorIso : Q.tensor X Q.unit ≅ X :=
  FiniteModuleRep.isoMk (ρ_ X.V) (rightUnitor_comm Q X)

end CatLib.QuasiBialgebra
