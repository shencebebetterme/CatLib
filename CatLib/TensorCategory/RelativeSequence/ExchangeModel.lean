/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:51:32 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.BalancedPair
public import CatLib.TensorCategory.Factorization.ExchangePair
public import CatLib.TensorCategory.Module.RelativeSliceAction
public import CatLib.TensorCategory.Module.SliceRestriction
public import CatLib.TensorCategory.Module.SliceConjugation

/-! # Realizing the exchanged factorization on the category of module functors -/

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
set_option maxHeartbeats 3600000


/-- Both factors of the exchanged diagram have the required action on
the balanced family. The first preserves the slice with a C-lineator.
The second generates the entire category of module functors. -/
theorem IsForward.exchange_model (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    (tc : TransitiveAction C L) (h : X.IsForward a (partner (d₀)) Z) :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    letI := (P).firstAction X.quotient
    letI := base_linear T V X.quotient
    ∃ (b : DualModel k X.middle N Z.middle) (e : U ≌ H),
      e.functor.Linear k ∧
      letI := b.monoidal
      letI := RestrictAction.action (reversedFunctor b.equiv.functor) (H)
      (letI := RestrictAction.action Z.swappedFirst (H)
       ∃ l : (G).LeftLinear C,
          let I' : ModuleFunctor C L (H) := { toFunctor := G, linear := l }
          letI := RightExactModuleFunctor.abelian k X.middle N W
          letI := (P).secondMonoidal X.quotient
          let ew := ModuleWeight.exact k ((baseChange T V X.quotient).transitive X.exact.1 ta tc)
          Nonempty (SliceAction Z.swappedFirst
            ((reversedFunctor ((P).secondLift X.quotient) ⋙ reversedFunctor (moritaHom k N ew ew)) ⋙
              dualTensorFunctor k (reversedFunctor b.equiv.functor) (H)) I')) ∧
      letI := RestrictAction.action (J₀) (H)
      Nonempty (FreeModulePresentation.pair Qᴹᵒᵖ (G) ≅
        ((unmopFunctor Q).prod (𝟭 L)) ⋙ S.tensor.obj ⋙ e.functor) := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := (P).firstAction X.quotient
  let := base_linear T V X.quotient
  let := a.monoidal
  let := (partner (d₀)).monoidal
  let : (Y₀).inverse.Monoidal := (Y₀).inverseMonoidal
  obtain ⟨b,r,s,t,sm,tm⟩ := h
  let := b.monoidal
  have p := (regular_square k C Z.second b.equiv.functor (doubleDualAction k Cᴹᵒᵖ N)
    (dualTensorFunctor k X.quotient N)).mp ⟨t,tm⟩
  obtain ⟨z,zm⟩ := Z.exchangeTranslations X.quotient b.equiv.functor p
  let ew := ModuleWeight.exact k ((baseChange T V X.quotient).transitive X.exact.1 ta tc)
  let act := (P).familySliceAction X.quotient (RestrictAction.linear_of_endofunctors X.quotient)
    (base_linear T V X.quotient) ew
  let := RightExactModuleFunctor.abelian k X.middle N W
  let := (P).secondMonoidal X.quotient
  have mark := act.restrict (reversedFunctor b.equiv.functor) Z.swappedFirst z
  obtain ⟨e,lin,⟨w⟩⟩ := X.balanced_pair a V S ta nz
  obtain ⟨y⟩ := Z.exchangePair b.equiv.functor (a.equiv.functor ⋙ (K)) s (G)
  exact ⟨b,e,lin,mark,⟨y ≪≫ Functor.isoWhiskerLeft ((unmopFunctor Q).prod (𝟭 L)) w.symm⟩⟩

end CatLib.RelativeSequence.Extension
