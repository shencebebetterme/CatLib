module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of finite-dimensional bialgebra representations

The action on `X ⊗ Y` is the composite of the coproduct with the two
actions on the tensor factors. Evaluating this composite on a pure
tensor of vectors gives a formula without a choice of Sweedler expansion.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory Coalgebra
open scoped TensorProduct
universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A]

section Algebra
variable [Algebra k A] (X Y : FiniteModuleRep k A)

/-- Fixing a vector turns the representation into a linear map out of the algebra. -/
def eval (x : X.V) : A →ₗ[k] X.V :=
  (LinearMap.applyₗ (R := k) x).comp X.ρ.toLinearMap

@[simp] theorem eval_apply (x : X.V) (a : A) : X.eval x a = X.ρ a x := rfl

/-- Intertwiners commute with evaluation. -/
theorem eval_map (f : X ⟶ Y) (x : X.V) :
    f.hom.hom ∘ₗ X.eval x = Y.eval (f.hom.hom x) :=
  LinearMap.ext fun a => f.comm a x

/-- The two commuting actions of `A` on the factors of the tensor product. -/
def tensorAction : A ⊗[k] A →ₐ[k] Module.End k (X.V ⊗[k] Y.V) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map X.ρ Y.ρ)

@[simp] theorem tensorAction_tmul (a b : A) :
    X.tensorAction Y (a ⊗ₜ[k] b) = TensorProduct.map (X.ρ a) (Y.ρ b) :=
  TensorProduct.ext' fun _ _ => rfl

/-- Evaluating the tensor action is the tensor product of the two evaluations. -/
theorem tensorAction_apply_tmul (t : A ⊗[k] A) (x : X.V) (y : Y.V) :
    X.tensorAction Y t (x ⊗ₜ[k] y) = TensorProduct.map (X.eval x) (Y.eval y) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]

end Algebra

section Bialgebra
variable [Bialgebra k A] (X Y : FiniteModuleRep k A)

/-- EGNO §5.2. The coproduct equips the ordinary tensor product of vector spaces
with a left `A`-action. -/
def tensor : FiniteModuleRep k A where
  V := X.V ⊗ Y.V
  finite := inferInstanceAs (FiniteDimensional k (X.V ⊗[k] Y.V))
  ρ := (X.tensorAction Y).comp (Bialgebra.comulAlgHom k A)

@[simp] theorem tensor_V : (tensor X Y).V = X.V ⊗ Y.V := rfl

theorem tensor_ρ (a : A) :
    (tensor X Y).ρ a = X.tensorAction Y (comul (R := k) a) := rfl

theorem tensor_ρ_apply_tmul (a : A) (x : X.V) (y : Y.V) :
    (tensor X Y).ρ a (x ⊗ₜ[k] y) =
      TensorProduct.map (X.eval x) (Y.eval y) (comul (R := k) a) :=
  tensorAction_apply_tmul X Y _ x y

theorem eval_tensor (x : X.V) (y : Y.V) :
    (tensor X Y).eval (x ⊗ₜ[k] y) =
      TensorProduct.map (X.eval x) (Y.eval y) ∘ₗ comul (R := k) :=
  LinearMap.ext fun a => tensor_ρ_apply_tmul X Y a x y

/-- The unit representation is the ground field with action through the counit. -/
def unit (k : Type u) (A : Type v) [Field k] [Ring A] [Bialgebra k A] : FiniteModuleRep k A where
  V := ModuleCat.of k k
  finite := inferInstanceAs (FiniteDimensional k k)
  ρ := (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k A)

@[simp] theorem unit_ρ_apply (a : A) (x : k) :
    (unit k A).ρ a x = counit (R := k) a * x := rfl

theorem eval_unit (r : k) :
    (unit k A).eval r = (LinearMap.mulRight k r) ∘ₗ counit (R := k) := rfl

variable {X Y} {X' Y' : FiniteModuleRep k A}

/-- Tensor products of intertwiners again intertwine the actions. -/
def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' where
  hom := f.hom ⊗ₘ g.hom
  comm a t := by
    change TensorProduct.map f.hom.hom g.hom.hom ((tensor X Y).ρ a t) =
      (tensor X' Y').ρ a (TensorProduct.map f.hom.hom g.hom.hom t)
    let p := TensorProduct.map f.hom.hom g.hom.hom
    suffices eq : p ∘ₗ (tensor X Y).ρ a = (tensor X' Y').ρ a ∘ₗ p from
      LinearMap.congr_fun eq t
    refine TensorProduct.ext' fun x y => ?_
    change p ((tensor X Y).ρ a (x ⊗ₜ[k] y)) = (tensor X' Y').ρ a (p (x ⊗ₜ[k] y))
    unfold p
    rw [tensor_ρ_apply_tmul, TensorProduct.map_tmul, tensor_ρ_apply_tmul, TensorProduct.map_map,
      eval_map, eval_map]

@[simp] theorem tensorMap_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorMap f g).hom = f.hom ⊗ₘ g.hom := rfl

end Bialgebra
end CatLib.FiniteModuleRep
