/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:44:39 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularLinear
public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularInput
public import CatLib.TensorCategory.DavydovYetter.Hopf.Cartier

/-! # The inner coproducts and final coaction in regular coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

open scoped ModuleCat
universe u
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  {C D : Type*} [Category.{u} C] [Category.{u} D]
  {L : D ⥤ C} {U : C ⥤ D} {a : L ⊣ U} {V : D ⥤ ModuleCat.{u} k}
local notation "G" => Adjunction.toComonad a
local notation "P" => CatLib.Bar.power (Comonad.toFunctor (G))
local notation "T" => CatLib.Bar.term (Comonad.toFunctor (G))
local notation "M" => fun X => CategoryTheory.Functor.obj V (U.obj X)
namespace RegularTest
variable (r : RegularTest H a V)
local notation "A" => fun n X => RegularTest.iterate r n (U.obj X)
local notation "Z" => fun n W => tensorPower H n (CategoryTheory.Functor.obj V (U.obj W))
variable (n : ℕ) (X Y : C)
local notation "∂" => CatLib.Bar.d (Adjunction.counit a)
local notation "δ" => fun X => LeftCoaction.coact (RegularTest.coaction r X)
variable [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [U.Additive] [U.Linear k] [V.Additive] [V.Linear k]

theorem value_sub (f g : T (n+1) X ⟶ Y) :
    r.value n X Y (f - g) = r.value n X Y f - r.value n X Y g :=
  map_sub (r.valueLinear n X Y) f g

omit [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [U.Additive] [U.Linear k] [V.Additive] [V.Linear k] in
theorem final (f : T 1 X ⟶ Y) (x : M X) :
    r.value 1 X Y (a.counit.app ((G).obj X) ≫ f) x =
      δ Y (r.value 0 X Y f x) := by
  have e : r.value 0 ((G).obj X) Y (a.counit.app ((G).obj X) ≫ f) = (V.map (U.map f)).hom := by
    apply LinearMap.ext
    intro z
    rw [value_zero, U.map_comp, V.map_comp]
    have h := congrArg (fun g => V.map g) (a.right_triangle_components ((G).obj X))
    rw [V.map_comp, V.map_id] at h
    exact congrArg (V.map (U.map f))
      (congrArg (fun g : M ((G).obj X) ⟶ M ((G).obj X) => g z) h)
  erw [r.value_succ 0, e, value_zero]
  exact r.natural f _

omit [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [U.Additive] [U.Linear k] [V.Additive] [V.Linear k] in
theorem split_coact (f : M X →ₗ[k] Z n Y) (x : M X) :
    (f.lTensor H).lTensor H ((δ X).lTensor H (δ X x)) =
      splitFirst H (Z n Y) (f.lTensor H (δ X x)) := by
  have h : (δ X).lTensor H (δ X x) = splitFirst H (M X) (δ X x) :=
    LinearMap.congr_fun (r.coaction X).coassoc x
  rw [h]
  exact splitFirst_natural H (W := M X) (W' := Z n Y) f _

theorem remaining (f : T (n+1) X ⟶ Y) (x : M X) :
    r.value (n+1) X Y ((∂) n ((G).obj X) ≫ f) x =
      cartierTail H (M Y) (δ Y) n (r.value n X Y f x) := by
  induction n generalizing X with
  | zero => exact r.final X Y f x
  | succ n ih =>
    let g := r.value n ((G).obj X) Y f
    have h : r.value (n+1) ((G).obj X) Y ((∂) (n+1) ((G).obj X) ≫ f) =
        (show M ((G).obj X) →ₗ[k] Z (n+1) Y from g.lTensor H ∘ₗ δ ((G).obj X)) -
          cartierTail H (M Y) (δ Y) n ∘ₗ g := by
      rw [CatLib.Bar.d_succ, Preadditive.sub_comp]
      erw [value_sub]
      exact congrArg₂ (· - ·) (LinearMap.ext (r.first n ((G).obj X) Y f))
        (LinearMap.ext (ih ((G).obj X) f))
    erw [r.value_succ (n+1) X Y, r.value_succ n X Y f, h, LinearMap.lTensor_sub]
    let u := r.universal (U.obj X) x
    let m := LinearMap.lTensor_comp_apply H (f := δ ((G).obj X)) (g := g.lTensor H) u
    let l := LinearMap.lTensor_comp_apply H (f := g) (g := cartierTail H (M Y) (δ Y) n) u
    exact congrArg₂ (fun a b : Z (n+2) Y => a - b)
      (m.trans (r.split_coact n ((G).obj X) Y g (V.map (a.unit.app (U.obj X)) x))) l

theorem value_d (f : T (n+1) X ⟶ Y) :
    r.value (n+1) X Y ((∂) (n+1) X ≫ f) =
      cartier H (M Y) (M X) (δ X) (δ Y) n (r.value n X Y f) := by
  rw [CatLib.Bar.d_succ, Preadditive.sub_comp]
  erw [value_sub]
  exact congrArg₂ (· - ·) (LinearMap.ext (r.first n X Y f)) (LinearMap.ext (r.remaining n X Y f))

end RegularTest

end CatLib.DavydovYetter.Hopf
