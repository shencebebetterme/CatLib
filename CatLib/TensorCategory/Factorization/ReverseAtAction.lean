/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:49:59 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseClasses

/-! # Reverse presentations for equal actions -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
open RelativeSequence IdentityLineator
variable {k : Type v} [Field k] {A C M Q : Type*} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
set_option quotPrecheck false
local notation "J" => slice S
local notation "K" => firstFactor c ⋙ X.second

variable [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k W]
    [LinearModuleCategory A M k]
    {D : Type*} [Category.{v} D] [FiniteTensorCategory k D] (a : DualModel k A M D)

local notation "Z₀" => rightAction S
local notation "L₀" => a.equiv.functor
variable {X c S} (x : Induced X c S)
local notation "I" => markedSlice (T := S) (i := X.first) x.marking
local notation "L" => ExtensionLift.lift X.first (I)
local notation "R" => pull (K) x.right k
local notation "λ₀" => ExtensionLift.atSlice X.first (I)

variable [u : MonoidalLeftAction D M]

/-- A reverse diagram for an action that is propositionally equal to
the evaluation action. The comparison is on the original module. -/
def Induced.RepresentsAt (Z : Extension D S) : Prop :=
  letI := a.monoidal
  letI := rightAction S
  letI := x.action
  letI := x.linear
  letI := x.orbit
  ∃ b : DualModel k X.middle W Z.middle,
    letI := b.monoidal
    ∃ (e : Z.inclusion ⋙ b.equiv.functor ≅ (L₀) ⋙ (L))
      (f : Z.quotient ≅ b.equiv.functor ⋙ (R)),
      e.hom.IsMonoidal ∧ f.hom.IsMonoidal ∧
      ∀ d m, HEq ((f.hom.app (Z.inclusion.obj d)).unmop.hom.hom.app ((J).obj m) ≫
        (e.hom.app d).unmop.hom.hom.app ((J).obj m) ≫
          (λ₀ ((L₀).obj d) m).hom) (Z.constraint d m).hom


/-- The reverse map with its codomain identified along equality of
the two module structures. -/
def betaAt (c : DualModel k C C Q) (S : DeligneTensorProduct.{v,v+1} k Q M W) (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    (e : a.evalAction = u) : ExFac k C A → ExtensionClasses D S := by
  subst u
  exact beta c S a ta nz

theorem Induced.RepresentsAt.beta_eq {Z : Extension D S}
    (h : x.RepresentsAt a Z)
    (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) (e : a.evalAction = u) :
    betaAt (c := c) (S := S) a ta nz e (Quot.mk Diagram.Equivalent X) =
      Quot.mk Extension.Equivalent Z := by
  subst u
  obtain ⟨b,i,f,im,fm,sq⟩ := h
  apply beta_eq X c S a ta nz
  exact ⟨x,b,i,f,im,fm,fun d m => eq_of_heq (sq d m)⟩

end CatLib.FiniteFactorization
