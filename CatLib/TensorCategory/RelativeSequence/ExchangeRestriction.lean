/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:05:08 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExchangeRepresentative
public import CatLib.TensorCategory.RelativeSequence.ExchangeMiddle
public import CatLib.TensorCategory.RelativeSequence.ExchangeComparison

/-! # The restriction model of the exchanged extension -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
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
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q : Type*} [Category.{v} Q]
    [FiniteTensorCategory k Q]
    (a : DualModel k A M Q)
    (X : Extension A T)

open FiniteFactorization
set_option quotPrecheck false
local notation "I" => markedSlice (i := X.inclusion) (T := T) X.marking
local notation "R" => ExtensionLift.orbit X.inclusion (I)
local notation "K" => ExtensionLift.lift X.inclusion (I)
variable [IsAlgClosed k] {L W U : Type (v+1)}
    [Category.{v} L] [Category.{v} W] [Category.{v} U]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)
    (S : DeligneTensorProduct.{v,v+1} k Q L U)

local notation "P" => base T V
local notation "H" => RightExactModuleFunctor X.middle N W k
local notation "G" => (P).balancedFamily X.quotient
open RelativeDeligneTensorProduct
attribute [local instance] FiniteTensorCategory.reverseTensor

local notation "d₀" => DualModel.oppositeEndpoint k C
local notation "u₀" => DualModel.oppositeEndpoint k Q
set_option maxHeartbeats 6600000


variable {D : Type*} [Category.{v} D] [FiniteTensorCategory k D] (c : DualModel k C L D)


set_option synthInstance.maxHeartbeats 160000

/-- The exchanged class has a representative with both arrows of (8).
The inclusion is the second lift as a tensor functor and the quotient
acts by restriction along the original inclusion. -/
theorem exchange_restriction (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    (tc : TransitiveAction C L) (nl : ∃ l : L, ¬ IsZero l) :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    letI := (P).firstAction X.quotient
    letI := base_linear T V X.quotient
    letI := c.evalAction
    ∃ Y : Extension D S,
      exchangeAt a ta nz tc nl S c T (Quot.mk Extension.Equivalent X) =
        Quot.mk Extension.Equivalent Y ∧
      letI := rightAction S
      letI := RestrictAction.action Y.quotient U
      letI := (P).secondMonoidal X.quotient
      letI := c.monoidal
      ∃ y : DualModel k X.middle W Y.middle, letI := y.monoidal
        ∃ z : Y.inclusion ⋙ y.equiv.functor ≅ c.equiv.functor ⋙ reversedFunctor ((P).secondLift X.quotient),
          z.hom.IsMonoidal ∧ RestrictionModel X.inclusion V S y.equiv := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := (P).firstAction X.quotient
  let := base_linear T V X.quotient
  let := c.evalAction
  obtain ⟨Z,h⟩ := exists_forward a (partner (d₀)) X ta nz
  obtain ⟨b,x,Y,w,q,e,l,⟨v⟩,⟨act⟩⟩ := IsForward.exchange_representative a X V S Z c ta nz tc nl h
  refine ⟨Y,q,?_⟩
  have ext := (canonical T X.inclusion X.quotient X.marking).2.extends_action
  have r := marked_restriction ((ext.normal_iff nz).mp X.exact.2) (X.transitive ta) nz X.marking W
  have tn := X.transitive ta
  have tw := (baseChange T V X.quotient).transitive X.exact.1 ta tc
  obtain ⟨m,hm⟩ := nz
  obtain ⟨y,hy⟩ := nl
  have nn : ∃ n : N, ¬ IsZero n := ⟨_,slice_nonzero (T := T) hm⟩
  have nw : ∃ w : W, ¬ IsZero w := by
    obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) y).exists_epi_simple hy
    obtain ⟨t,_,_⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
    exact ⟨(V.exteriorSimpleEquiv (s,t)).rep,Simple.not_isZero _⟩
  let := b.monoidal
  let := RightExactModuleFunctor.abelian k X.middle N W
  let := RestrictAction.action (reversedFunctor b.equiv.functor) (H)
  let : MonoidalLeftAction Z.middleᴹᵒᵖ U := x.action
  let : LinearModuleCategory Z.middleᴹᵒᵖ U k := x.linear
  let := rightAction S
  obtain ⟨d,inc,f,hi,_,_⟩ := w
  let := c.monoidal
  let := (P).secondMonoidal X.quotient
  let := RestrictAction.action Z.swappedFirst U
  let := RestrictAction.action Z.swappedFirst (H)
  let : (ExtensionLift.orbit Z.swappedFirst
    (markedSlice (i := Z.swappedFirst) (T := S) x.marking)).IsEquivalence := x.orbit
  obtain ⟨y,z,hz,g⟩ := b.marked_postcomposition d Z.swappedFirst
    (markedSlice (i := Z.swappedFirst) (T := S) x.marking) Y.inclusion c.equiv.functor
    (reversedFunctor ((P).secondLift X.quotient)) (ModuleWeight.exact k tn) nn tw nw inc hi e
    { toFunctor := G, linear := l } act v
  let := RestrictAction.action Y.quotient U
  let := RestrictAction.action X.inclusion W
  let := RestrictAction.action X.inclusion N
  let J := InducedModule.restriction X.inclusion (I) («P» := W)
  let : J.IsEquivalence := r
  refine ⟨y,z,hz,e.toFunctor.asEquivalence.trans J.asEquivalence,?_,?_⟩
  · intro z
    let u : slice S ⋙ e.toFunctor ≅ (G) := ModuleFunctor.forget.mapIso v
    let K' := J ⋙ (rightExactModuleFunctor A M W k).ι ⋙ ModuleFunctor.forget
    refine ⟨(K'.mapIso (u.app z) ≪≫ ?_).symm⟩
    refine NatIso.ofComponents (fun m => (unitBase T V).app (z,m)) ?_
    intro m n j
    exact (unitBase T V).hom.naturality (𝟙 z ×ₘ j)
  · intro B z
    let u := (slice S).obj z
    let F := e.toFunctor.obj u
    let D' := (y.equiv.functor.obj B).unmop
    let L' := (RestrictAction.restrictionExact X.inclusion N W k).obj F
    let M' := (RestrictAction.restrictionExact X.inclusion W W k).obj D'
    let α : (postcompose N M').obj L' ≅
        (RestrictAction.restrictionExact X.inclusion N W k).obj ((postcompose N D').obj F) :=
      ObjectProperty.isoMk _ (RestrictAction.compIso X.inclusion F.obj D'.obj)
    let β := (ModuleFunctor.forget.mapIso ((rightExactModuleFunctor Qᴹᵒᵖ U U k).ι.mapIso
      (f.app B).unmop)).app u
    exact ⟨J.mapIso (e.toFunctor.mapIso β ≪≫ (g B).some.app u) ≪≫
      (precompose W (I)).mapIso α.symm ≪≫ (compAssoc (I) L' M').symm⟩

end CatLib.RelativeSequence.Extension
