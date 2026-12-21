/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:10:31 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseExact
public import CatLib.TensorCategory.Factorization.InducedTransport
public import CatLib.TensorCategory.RelativeSequence.DualRealization

/-! # Realizing the reverse extension with fixed endpoints -/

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

/-- Realize the reverse extension on the specified induced module. -/
theorem Induced.exists_reverse (x : Induced X c S) (ta : TransitiveAction A M)
    (nz : ∃ m : M, ¬ IsZero m) :
    letI := a.evalAction
    ∃ Z : Extension D S, x.Represents a Z := by
  let := x.action
  let := x.linear
  let := x.orbit
  let := a.monoidal
  obtain ⟨m,hm⟩ := nz
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation (ModuleWeight.exact k x.transitive)
    (x.transitive.indecomposable k) ⟨_,slice_nonzero (T := S) hm⟩
  let := b.monoidal
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let : b.equiv.counitIso.hom.IsMonoidal := inferInstanceAs b.equiv.counit.IsMonoidal
  let P := a.equiv.functor ⋙ ExtensionLift.lift X.first
    (markedSlice (T := S) (i := X.first) x.marking)
  let i := P ⋙ b.equiv.inverse
  let e : i ⋙ b.equiv.functor ≅ P :=
    Functor.associator P b.equiv.inverse b.equiv.functor ≪≫
      Functor.isoWhiskerLeft P b.equiv.counitIso ≪≫ Functor.rightUnitor P
  let : e.hom.IsMonoidal := by
    simp only [e,Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  obtain ⟨Z,h,_⟩ := x.reverse_extension a b i e ta ⟨m,hm⟩
  exact ⟨Z,h⟩

/-- Realize the reverse diagram for every nonzero exact indecomposable M
on a fixed Deligne tensor product and with both endpoint duals fixed. -/
theorem Diagram.exists_reverse (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := a.evalAction
    ∃ Z : Extension D S, X.IsReverse c S a Z := by
  obtain ⟨x⟩ := X.induced c S ta
  obtain ⟨Z,h⟩ := Induced.exists_reverse X c S a x ta nz
  exact ⟨Z,x,h⟩

end CatLib.FiniteFactorization
