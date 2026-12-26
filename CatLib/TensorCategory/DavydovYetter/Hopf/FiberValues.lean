/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:23:13 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.ScalarEquiv
public import CatLib.TensorCategory.DavydovYetter.Hopf.Inclusion
public import CatLib.TensorCategory.DavydovYetter.FiberComparison

/-! # The regular tensor is preserved by change to the forgetful functor
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
open YetterDrinfeld
local notation "U" => forgetFinite k H
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "G" => Bar.comonad (T)
local notation "K" => Bar.comonad (P)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "R₁" => RelativeCenter (forgetFinite k H)
local notation "t" => identityTest k H
local notation "p₀" => fiberTest k H
local notation "J₁" => 𝟙_ (Z)
local notation "J₂" => 𝟙_ (R₁)
local notation "a₀" => Sigma.snd (cofreeAdjunction k H)
local notation "E" => Bar.interchange (P) (T) (a₀)
local notation "b₀" => Bar.baseChange (P) (T)
local notation "u₀" => Bar.pushUnit (U)
local notation "Y₁" => CategoryTheory.Functor.obj (Y)
local notation "G₁" => CategoryTheory.Functor.obj (Comonad.toFunctor (G))
local notation "G₂" => CategoryTheory.Functor.obj (Comonad.toFunctor (K))
variable (n : ℕ) (A : RelativeCenter (𝟭 (FiniteModuleRep k H)))

theorem baseChange_unit_apply (x : A.1.V) :
    (b₀ A).f.hom.hom (((P).unit (Y₁ A).1).hom.hom x) = ((T).unit A.1).hom.hom x :=
  congrArg (fun f : (Y₁ A).1 ⟶ (Y₁ (G₁ A)).1 => f.hom.hom x)
    (Bar.unit_baseChange (P) (T) A)

theorem universal_baseChange (x : A.1.V) :
    (b₀ A).f.hom.hom.lTensor H ((p₀).universal (Y₁ A).1 x) = (t).universal A.1 x :=
  ((p₀).natural (b₀ A) (((P).unit (Y₁ A).1).hom.hom x)).trans
    (congrArg (coefficient k H (Y₁ (G₁ A))) (baseChange_unit_apply k H A x))

/-- Change every bar factor by the free-object comparison. -/
def fiberBar (f : Bar.source (T) n A ⟶ J₁) : Bar.source (P) n (Y₁ A) ⟶ J₂ :=
  ((E).iterate (n+1) A).hom ≫ (Y).map f ≫ (u₀).hom

theorem fiberBar_step (f : Bar.source (T) (n+1) A ⟶ J₁) :
    (p₀).value n (G₂ (Y₁ A)) (J₂) (fiberBar k H (n+1) A f) =
      (p₀).value n (Y₁ (G₁ A)) (J₂) (fiberBar k H n (G₁ A) f) ∘ₗ
        (b₀ A).f.hom.hom := by
  rw [fiberBar, CatLib.Bar.Interchange.iterate, Iso.trans_hom, assoc]
  exact LinearMap.ext ((p₀).value_map n (Y₁ (G₁ A)) (J₂) (b₀ A) (fiberBar k H n (G₁ A) f))

theorem fiberBar_value (f : Bar.source (T) n A ⟶ J₁) :
    (p₀).value n (Y₁ A) (J₂) (fiberBar k H n A f) = (t).value n A (J₁) f := by
  induction n generalizing A with
  | zero =>
    apply LinearMap.ext
    intro x
    refine ((p₀).value_zero (Y₁ A) (J₂) _ x).trans (Eq.trans ?_
      ((t).value_zero A (J₁) f x).symm)
    exact congrArg f.f.hom.hom (baseChange_unit_apply k H A x)
  | succ n ih =>
    apply LinearMap.ext
    intro x
    refine ((p₀).value_succ n (Y₁ A) (J₂) _ x).trans (Eq.trans ?_
      ((t).value_succ n A (J₁) f x).symm)
    rw [fiberBar_step, ih (G₁ A) f, LinearMap.lTensor_comp_apply]
    exact congrArg (((t).value n (G₁ A) (J₁) f).lTensor H) (universal_baseChange k H A x)

end CatLib.DavydovYetter.Hopf
