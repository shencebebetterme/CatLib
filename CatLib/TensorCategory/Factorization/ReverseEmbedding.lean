/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:05:48 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseDiagram
public import CatLib.TensorCategory.Module.MarkSquare
public import CatLib.TensorCategory.Module.LiftedLineator
public import CatLib.TensorCategory.RelativeSequence.DualEmbedding

/-! # The embedding and its marking in the reverse sequence -/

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

variable {E : Type (v+1)} [Category.{v} E] [FiniteTensorCategory k E]
    (b : letI := x.action; letI := x.linear; DualModel k X.middle W E)
    (i : D ⥤ E) [i.Monoidal]
    (e : letI := x.action; letI := x.linear; letI := x.orbit
         i ⋙ b.equiv.functor ≅ a.equiv.functor ⋙ ExtensionLift.lift X.first
           (markedSlice (T := S) (i := X.first) x.marking))
    [em : letI := x.action; letI := x.linear; letI := x.orbit
          letI := a.monoidal; letI := b.monoidal; e.hom.IsMonoidal]

omit [LinearModuleCategory A M k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k W] in
theorem Induced.lift_full :
    letI := x.action
    letI := x.linear
    letI := x.orbit
    (L).Full := by
  let := x.action
  let := x.linear
  let := x.orbit
  let := RestrictAction.action X.first W
  let : (I).obj.toFunctor.Full := slice_full S
  let : (I).obj.toFunctor.Faithful := slice_faithful S
  let := ModuleFunctor.postcompose_full (I).obj
  let : (unmopFunctor (RightExactModuleFunctor A M M k)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_functor
  let : (postcompose M (I)).Full := by
    constructor
    intro P P' f
    obtain ⟨u,r⟩ := ((I).obj.postcompose M).map_surjective
      (show ((I).obj.postcompose M).obj P.obj ⟶ ((I).obj.postcompose M).obj P'.obj from f.hom)
    exact ⟨ObjectProperty.homMk u,ObjectProperty.hom_ext _ r⟩
  unfold ExtensionLift.lift
  infer_instance

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k W] in
include e em in
theorem Induced.kernel_mark :
    letI := x.action
    letI := x.linear
    letI := x.orbit
    letI := a.evalAction
    letI := b.evalAction
    letI := RestrictAction.action i W
    ∃ _l : (J).LeftLinear D, ∀ d m, μₗ (J) d m =
      (e.hom.app d).unmop.hom.hom.app ((J).obj m) ≫ (λ₀ ((L₀).obj d) m).hom := by
  let := x.action
  let := x.linear
  let := x.orbit
  let := a.monoidal
  let := b.monoidal
  exact MarkedTriangle.square a.equiv.functor b.equiv.functor i (L) e (J)
    (ExtensionLift.dualLinear X.first (I))

include e em in
theorem Induced.embedding (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    ∃ (_ : i.Additive) (_ : IsTensorFunctor k i), i.Full := by
  let := x.action
  let := x.linear
  let := x.orbit
  let := a.evalAction
  let := b.evalAction
  let := RestrictAction.action i W
  obtain ⟨l,_⟩ := x.kernel_mark a b i e
  obtain ⟨m,hm⟩ := nz
  let : (J).Linear k := (S.tensor.property.2 _).2
  let : PreservesFiniteColimits (J) := (S.tensor.property.2 _).1
  let u : i ⋙ actionRight E ((J).obj m) ≅ actionRight D m ⋙ (J) :=
    NatIso.ofComponents (fun d => μₗIso (J) d m) (fun f => μₗ_naturality_left (J) f m)
  obtain ⟨ia,it⟩ := a.tensor_of_intertwiner b ta x.transitive (J) m
    (slice_nonzero (T := S) hm) i u
  let := x.lift_full
  exact ⟨ia,it,Functor.Full.of_comp_faithful_iso e⟩

end CatLib.FiniteFactorization
