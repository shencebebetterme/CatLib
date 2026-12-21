/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:59:20 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExchangeInduced
public import CatLib.TensorCategory.RelativeSequence.ExchangeClasses

/-! # A representative of the exchanged class on the balanced module -/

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


variable {D : Type*} [Category.{v} D] [FiniteTensorCategory k D] (c : DualModel k C L D)

/-- Any realization of the reverse diagram of the exchanged
factorization gives the prescribed class. -/
theorem IsForward.exchange_eq (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    (tc : TransitiveAction C L) (nl : ∃ l : L, ¬ IsZero l)
    (h : X.IsForward a (partner (d₀)) Z) :
    letI := c.evalAction
    ∀ Y : Extension D S, Z.swapTensor.IsReverse (u₀) S c Y →
      exchangeAt a ta nz tc nl S c T (Quot.mk Extension.Equivalent X) =
        Quot.mk Extension.Equivalent Y := by
  let := c.evalAction
  let := c.evalLinear (ModuleWeight.exact k tc)
  intro Y hY
  let c' := c.transpose (ModuleWeight.exact k tc) nl
  apply (factorizationEquiv S c' (u₀) (c.evalTransitive tc) nl).injective
  rw [exchangeAt,exchange_factorization]
  have p := alpha_eq a (partner (d₀)) X ta nz h
  have q := alpha_eq c' (partner (u₀)) Y (c.evalTransitive tc) nl
    (Diagram.IsReverse.recover Z.swapTensor (u₀) S c tc nl hY)
  exact (congrArg (swapTensorEquiv (k := k) (C := C) (A := Q)) p).trans q.symm

/-- The exchanged class is represented by dualizing the induced
action on the balanced family, with its generating slice identified
as a C-module functor. -/
theorem IsForward.exchange_representative (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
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
    letI := c.evalAction
    ∃ (b : DualModel k X.middle N Z.middle) (x : Induced Z.swapTensor (u₀) S),
      ∃ Y : Extension D S, x.Represents c Y ∧
      exchangeAt a ta nz tc nl S c T (Quot.mk Extension.Equivalent X) =
        Quot.mk Extension.Equivalent Y ∧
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
  let := c.evalAction
  obtain ⟨b,x,e,l,v⟩ := IsForward.exchange_induced a X V S Z ta nz tc nl h
  obtain ⟨Y,w⟩ := Induced.exists_reverse Z.swapTensor (u₀) S c x tc nl
  exact ⟨b,x,Y,w,IsForward.exchange_eq a X S Z c ta nz tc nl h Y ⟨x,w⟩,e,l,v⟩

end CatLib.RelativeSequence.Extension
