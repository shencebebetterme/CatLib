/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:22:13 +08:00
-/
module
public import CatLib.TensorCategory.Module.RestrictedBimodule
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.TensorCategory.Module.LineatorUnit

public import CatLib.TensorCategory.Module.BalancedExtension
public import CatLib.TensorCategory.Module.BalancedTriple
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-! # Restriction of bimodules and balanced products along a tensor equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] {M N : Type*} [Category* M] [Category* N]
    [MonoidalRightAction B M] [MonoidalRightAction B N]

/-- The right lineator is obtained by restricting over the reversed tensor categories. -/
@[instance_reducible] def restrictRight (L : M ⥤ N) [L.RightLinear B] :
    letI := right e M
    letI := right e N
    L.RightLinear A := by
  let R := restrict (reversedFunctor e) (ModuleFunctor.ofRightLinear B L)
  letI := right e M
  letI := right e N
  letI : L.LaxLeftLinear Aᴹᵒᵖ := {
    μₗ Y m := Functor.LaxRightLinear.μᵣ L m (e.obj Y.unmop)
    μₗ_naturality_left {_ _} f m := Functor.LaxRightLinear.μᵣ_naturality_right L m (e.map f.unmop)
    μₗ_naturality_right Y {_ _} f := Functor.LaxRightLinear.μᵣ_naturality_left L f (e.obj Y.unmop)
    μₗ_associativity X Y m := by
      let := action (reversedFunctor e) M
      let := action (reversedFunctor e) N
      exact μₗ_associativity R.toFunctor X Y m
    μₗ_unitality m := by
      let := action (reversedFunctor e) M
      let := action (reversedFunctor e) N
      exact μₗ_unitality (C := Aᴹᵒᵖ) R.toFunctor m }
  letI (X : Aᴹᵒᵖ) (m : M) : IsIso (μₗ L X m) :=
    inferInstanceAs (IsIso (Functor.LaxRightLinear.μᵣ L m (e.obj X.unmop)))
  exact ModuleFunctor.toRightLinear (D := A) (M := M) (N := N)
    {toFunctor := L,linear := ModuleInternalHom.leftLinearOfIsIso L}

section
variable {D : Type*} [Category* D] [MonoidalCategory D]
    [MonoidalLeftAction D M] [d : BimoduleCategory D B M]

variable (M) in
/-- Restrict the right action while retaining the left action. -/
@[instance_reducible] def bimoduleRight :
    letI := right e M
    BimoduleCategory D A M := by
  letI := right e M
  refine {
    translation := fun Y => d.translation (e.obj Y)
    naturality := fun g X => d.naturality (e.map g) X
    tensor := ?_
    unit := ?_ }
  · intro X m Y Z
    let T := fun Y : B => MonoidalRightAction.actionRight M Y
    let f := Functor.LaxMonoidal.μ e Y Z
    change μₗ (T (e.obj Z)) X (m ⊙ᵣ e.obj Y) ≫
      μₗ (T (e.obj Y)) X m ⊵ᵣ e.obj Z ≫
        ((αᵣ (X ⊙ₗ m) (e.obj Y) (e.obj Z)).inv ≫ (X ⊙ₗ m) ⊴ᵣ f) =
      X ⊴ₗ ((αᵣ m (e.obj Y) (e.obj Z)).inv ≫ m ⊴ᵣ f) ≫
        μₗ (T (e.obj (Y ⊗ Z))) X m
    have a := d.naturality f X m
    rw [reassoc_of% (d.tensor X m (e.obj Y) (e.obj Z)),
      MonoidalLeftAction.actionHomRight_comp,Category.assoc]
    exact congrArg (_ ≫ ·) a
  · intro X m
    let u := Functor.OplaxMonoidal.η e
    change μₗ (MonoidalRightAction.actionRight M (e.obj (𝟙_ A))) X m ≫
      ((X ⊙ₗ m) ⊴ᵣ u ≫ (ρᵣ[B] (X ⊙ₗ m)).hom) =
      X ⊴ₗ (m ⊴ᵣ u ≫ (ρᵣ[B] m).hom)
    erw [reassoc_of% (d.naturality u X m), d.unit, MonoidalLeftAction.actionHomRight_comp]
    rfl

end

variable [MonoidalLeftAction B M] [MonoidalLeftAction B N]
  [d : BimoduleCategory B B M] [BimoduleCategory B B N]

variable (M) in
/-- Restriction on both sides is the composite of the two one-sided restrictions. -/
@[instance_reducible] def bimoduleBoth :
    letI := action e M
    letI := right e M
    BimoduleCategory A A M := by
  letI := action e M
  letI := bimodule e B M
  exact bimoduleRight e M

variable {P : Type*} [Category* P] [MonoidalRightAction B P] [MonoidalLeftAction B P]
    [BimoduleCategory B B P]

def outer {R : BalancedBifunctor B M N P} (h : R.OuterActions B B) :
    letI := action e M
    letI := right e M
    letI := action e N
    letI := right e N
    letI := action e P
    letI := right e P
    letI := bimoduleBoth e M
    letI := bimoduleBoth e N
    letI := bimoduleBoth e P
    (R.changeBase e).OuterActions A A := by
  letI := action e M
  letI := right e M
  letI := action e N
  letI := right e N
  letI := action e P
  letI := right e P
  letI := bimoduleBoth e M
  letI := bimoduleBoth e N
  letI := bimoduleBoth e P
  let := h.rightLinear
  exact {
    leftLinear := fun n => (restrict e (M := M) (N := P) {toFunctor := R.first n,linear := h.leftLinear n}).linear
    rightLinear := fun m => restrictRight e (R.second m)
    left_naturality := fun X => h.left_naturality (e.obj X)
    right_naturality := fun f n Y => h.right_naturality f n (e.obj Y)
    interchange := fun X m n Y => h.interchange (e.obj X) m n (e.obj Y)
    balance_left := fun X m Z => h.balance_left (e.obj X) m (e.obj Z)
    balance_right := fun m Z n Y => h.balance_right m (e.obj Z) n (e.obj Y) }

open Functor.LaxMonoidal Functor.Monoidal

/-- The tensorator of a monoidal functor intertwines both translations
of the regular bimodule with the restricted regular actions. -/
def regularFunctor :
    letI := action e B
    letI := right e B
    letI := bimoduleBoth e B
    BimoduleFunctor A A A B := by
  letI := action e B
  letI := right e B
  letI := bimoduleBoth e B
  letI : e.LeftLinear A := ModuleLineator.ofTensor e (μIso e)
    (fun f m => μ_natural_left e f m) (fun X {_ _} f => μ_natural_right e X f)
    (fun X Y m => (Category.assoc _ _ _).trans (associativity_inv e X Y m).symm)
  letI : e.LeftLinear Aᴹᵒᵖ := ModuleLineator.ofTensor e (fun X m => μIso e m X.unmop)
    (fun f m => μ_natural_right e m f.unmop) (fun X {_ _} f => μ_natural_left e f X.unmop)
    (fun X Y m => (Category.assoc _ _ _).trans (associativity e m Y.unmop X.unmop).symm)
  exact {
    toFunctor := e
    interchange := fun X Y Z => (associativity_inv e X Y Z).symm }

/-- The regular bimodule equivalence retaining the chosen marking. -/
def regularEquivalence [e.IsEquivalence] :
    letI := action e B
    letI := right e B
    letI := bimoduleBoth e B
    BimoduleCategoryEquivalence A A A B := by
  letI := action e B
  letI := right e B
  letI := bimoduleBoth e B
  letI : (regularFunctor e).toFunctor.IsEquivalence := inferInstanceAs e.IsEquivalence
  exact (regularFunctor e).asEquivalence

end CatLib.RestrictAction
