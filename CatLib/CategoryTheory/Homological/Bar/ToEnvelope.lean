/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:02:53 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.FromEnvelope

/-! # Enveloping action of an arbitrary internal bimodule in modules
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
variable (k A B : Type u) [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
local notation "R" => A ⊗[k] Bᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A
local notation "b₀" => algebraObject k B

variable (M : Bimod (algebraObject k A) (algebraObject k B))

def left : A →ₐ[k] Module.End k M.X := by
  refine AlgHom.ofLinearMap (TensorProduct.curry (M := A) (N := M.X) M.actLeft.hom) ?_ ?_
  · ext x
    have e : M.actLeft.hom (algebraMap k A 1 ⊗ₜ[k] x) = (1 : k) • x :=
      congrArg (fun f : ModuleCat.of k (k ⊗[k] M.X) ⟶ M.X => f.hom (1 ⊗ₜ[k] x)) M.one_actLeft
    rw [map_one, one_smul] at e
    exact e
  · intro a b
    ext x
    exact congrArg (fun f : ModuleCat.of k ((A ⊗[k] A) ⊗[k] M.X) ⟶ M.X =>
      f.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] x)) M.left_assoc

def right : Bᵐᵒᵖ →ₐ[k] Module.End k M.X := by
  refine AlgHom.ofLinearMap ((TensorProduct.curry (M := M.X) (N := B) M.actRight.hom).flip.comp
    (MulOpposite.opLinearEquiv k).symm.toLinearMap) ?_ ?_
  · ext x
    have e : M.actRight.hom (x ⊗ₜ[k] algebraMap k B 1) = (1 : k) • x :=
      congrArg (fun f : ModuleCat.of k (M.X ⊗[k] k) ⟶ M.X => f.hom (x ⊗ₜ[k] 1)) M.actRight_one
    rw [map_one, one_smul] at e
    exact e
  · intro a b
    ext x
    exact congrArg (fun f : ModuleCat.of k (M.X ⊗[k] (B ⊗[k] B)) ⟶ M.X =>
      f.hom (x ⊗ₜ[k] (b.unop ⊗ₜ[k] a.unop))) M.right_assoc

theorem commute (a : A) (b : Bᵐᵒᵖ) : Commute (left k A B M a) (right k A B M b) := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun f : ModuleCat.of k ((A ⊗[k] M.X) ⊗[k] B) ⟶ M.X =>
    f.hom ((a ⊗ₜ[k] x) ⊗ₜ[k] b.unop)) M.middle_assoc.symm

def action : (R) →ₐ[k] Module.End k M.X :=
  Algebra.TensorProduct.lift (left k A B M) (right k A B M) (commute k A B M)

theorem action_tmul (a : A) (b : Bᵐᵒᵖ) (x : M.X) :
    action k A B M (a ⊗ₜ[k] b) x =
      M.actLeft.hom (a ⊗ₜ[k] M.actRight.hom (x ⊗ₜ[k] b.unop)) := rfl

def asModule : ModuleCat.{u} (R) :=
  letI := Module.compHom M.X (action k A B M).toRingHom
  ModuleCat.of (R) M.X

/-- The restricted ground action is the original scalar multiplication. -/
def identify : (U).obj (asModule k A B M) ≃ₗ[k] M.X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change action k A B M (algebraMap k (R) r) (show M.X from x) = r • (show M.X from x)
    rw [(action k A B M).commutes]
    rfl

def identifyIso : ofModule k A B (asModule k A B M) ≅ M := by
  refine Bimod.isoOfIso (identify k A B M).toModuleIso ?_ ?_
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext' (M := A) (N := (U).obj (asModule k A B M))
    intro a x
    change left k A B M a (right k A B M 1 (show M.X from x)) =
      left k A B M a (show M.X from x)
    rw [map_one, Module.End.one_apply]
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext' (M := (U).obj (asModule k A B M)) (N := B)
    intro x b
    change left k A B M 1 (right k A B M (MulOpposite.op b) (show M.X from x)) =
      right k A B M (MulOpposite.op b) (show M.X from x)
    rw [map_one, Module.End.one_apply]

instance : (toBimodule k A B).EssSurj where
  mem_essImage M := ⟨asModule k A B M, ⟨identifyIso k A B M⟩⟩

end CatLib.Enveloping
