/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:54:16 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MoritaDual
public import CatLib.TensorCategory.Module.MoritaWitness
public import CatLib.TensorCategory.Module.TransitiveGenerator

/-! # Exactness and transitivity on the exchanged module category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear

open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteTensorCategory.reverseTensor
variable {k : Type v} [Field k] [IsAlgClosed k] {B N W Z : Type*}
    [Category.{v} B] [Category.{v} N] [Category.{v} W] [Category.{v} Z]
    [FiniteTensorCategory k B] [FiniteTensorCategory k Z]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (b : DualModel k B N Z)
local notation "D₀" => (DualModuleCategory B N k)ᴹᵒᵖ
local notation "H" => RightExactModuleFunctor B N W k
local notation "F" => reversedFunctor b.equiv.functor

/-- The opposite of the first dual acts transitively on the mixed
functor category. This follows from the local Morita equivalence. -/
theorem precomposition_transitive (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (tw : TransitiveAction B W) (nw : ∃ w : W, ¬ IsZero w) :
    letI := b.monoidal
    letI := RightExactModuleFunctor.abelian k B N W
    letI := RestrictAction.action (F) (H)
    LinearModuleCategory Zᴹᵒᵖ (H) k ∧ TransitiveAction Zᴹᵒᵖ (H) := by
  let := b.monoidal
  let := b.additive
  let := b.linear
  let ew := ModuleWeight.exact k tw
  let d := reverseFiniteMultitensorOfExact k en
  let : RigidCategory (D₀) := d.rigid
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  let := RightExactModuleFunctor.abelian k B N W
  obtain ⟨fin,lin,et⟩ := moritaImage k en ew
  obtain ⟨Q,_,_,a,_⟩ := exists_evaluation ew (tw.indecomposable k) nw
  let G := moritaHomEquivalence k N en ew ew (faithful_of_nonzero (C := B) k nn)
  let : G.functor.Monoidal := moritaHom_monoidal k N ew
  let : G.functor.Linear k := moritaHom_linear k N ew ew
  let : G.symm.functor.Monoidal := G.inverseMonoidal
  let : G.symm.functor.Linear k := CategoryTheory.Equivalence.inverseLinear k G
  let t := MoritaDualEquivalence.ofEndComparison G.symm (witness a)
  let : (F).IsEquivalence := (reversedEquivalence b.equiv).isEquivalence_functor
  let : (F).Additive := Functor.additive_of_preserves_binary_products _
  let : (F).Linear k := by
    constructor
    intro X Y f r
    exact Quiver.Hom.unmop_inj (b.equiv.functor.map_smul r f.unmop)
  let := RestrictAction.action (F) (H)
  let := RestrictAction.linear (F) (M := H) k
  let v := t.restrictAlong (F)
  have ev := RestrictAction.exact (F) et
  exact ⟨inferInstance,transitive_of_reachable k ev (v.reachable ev)⟩

end CatLib.RelativeSequence.DualModel
