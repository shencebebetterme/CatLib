/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:57:48 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExchangeModel
public import CatLib.TensorCategory.RelativeSequence.ExchangeAction
public import CatLib.TensorCategory.Factorization.InducedAlong

/-! # The induced module of the exchanged factorization -/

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
variable (Z : Diagram k Cᴹᵒᵖ Q)
local notation "d₀" => DualModel.oppositeEndpoint k C
local notation "u₀" => DualModel.oppositeEndpoint k Q
local notation "J₀" => firstFactor (u₀) ⋙ reversedFunctor Z.first
local notation "Y₀" => ModuleFunctor.regularDualEquivalence k C
set_option maxHeartbeats 6600000


/-- The exchanged factorization acts on Q ⊠ L by the induced action,
with the prescribed generating C-module functor given by balancing. -/
theorem IsForward.exchange_induced (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    (tc : TransitiveAction C L) (nl : ∃ l : L, ¬ IsZero l)
    (h : X.IsForward a (partner (d₀)) Z) :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    letI := (P).firstAction X.quotient
    letI := base_linear T V X.quotient
    ∃ (b : DualModel k X.middle N Z.middle) (x : Induced Z.swapTensor (u₀) S),
      letI := b.monoidal
      letI := RestrictAction.action (reversedFunctor b.equiv.functor) (H)
      letI : MonoidalLeftAction Z.middleᴹᵒᵖ U := x.action
      ∃ e : ModuleEquivalence Z.middleᴹᵒᵖ U (H),
        letI := RestrictAction.action Z.swappedFirst U
        letI := RestrictAction.action Z.swappedFirst (H)
        ∃ l : (G).LeftLinear C,
          let J : ModuleFunctor C L U := { toFunctor := slice S, linear := x.marking }
          let I' : ModuleFunctor C L (H) := { toFunctor := G, linear := l }
          Nonempty (J.comp (RestrictAction.restrict Z.swappedFirst e.toModuleFunctor) ≅ I') ∧
          letI := RightExactModuleFunctor.abelian k X.middle N W
          letI := (P).secondMonoidal X.quotient
          let ew := ModuleWeight.exact k ((baseChange T V X.quotient).transitive X.exact.1 ta tc)
          Nonempty (SliceAction Z.swappedFirst
            ((reversedFunctor ((P).secondLift X.quotient) ⋙ reversedFunctor (moritaHom k N ew ew)) ⋙
              dualTensorFunctor k (reversedFunctor b.equiv.functor) (H)) I') := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := (P).firstAction X.quotient
  let := base_linear T V X.quotient
  obtain ⟨b,e,lin,⟨l,act⟩,⟨p⟩⟩ := IsForward.exchange_model a X V S Z ta nz tc h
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
  obtain ⟨linH,th⟩ := b.precomposition_transitive (ModuleWeight.exact k tn) nn tw nw
  let : MonoidalLeftAction Z.swapTensor.middle (H) :=
    RestrictAction.action (reversedFunctor b.equiv.functor) (H)
  let : LinearModuleCategory Z.swapTensor.middle (H) k := linH
  obtain ⟨x,E,v⟩ := Induced.along Z.swapTensor (u₀) S (G) l e p th
  exact ⟨b,x,E,l,v,act⟩

end CatLib.RelativeSequence.Extension
