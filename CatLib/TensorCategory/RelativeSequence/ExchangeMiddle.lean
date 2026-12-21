/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:00:56 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExchangeAction

/-! # The middle dual of the exchanged extension -/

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
set_option quotPrecheck false
local notation "D₀" => (DualModuleCategory B N k)ᴹᵒᵖ
local notation "H" => RightExactModuleFunctor B N W k
local notation "F" => reversedFunctor b.equiv.functor

variable {U E : Type*} [Category.{v} U] [Category.{v} E]
    [Abelian U] [Linear k U] [FiniteTensorCategory k E]
    [MonoidalLeftAction Zᴹᵒᵖ U] [LinearModuleCategory Zᴹᵒᵖ U k]
    (d : DualModel k Zᴹᵒᵖ U E)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

/-- Endofunctors of the exchanged module are precisely the module
endofunctors of W acting by postcomposition. The comparison is natural
in every object of U. -/
theorem postcomposition_dual (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (tw : TransitiveAction B W) (nw : ∃ w : W, ¬ IsZero w) :
    letI := b.monoidal
    letI := RightExactModuleFunctor.abelian k B N W
    letI := RestrictAction.action (F) (H)
    ∀ T : ModuleEquivalence Zᴹᵒᵖ U (H),
      ∃ y : DualModel k B W E, ∀ X : E, Nonempty
        ((d.equiv.functor.obj X).unmop.obj.toFunctor ⋙ T.toFunctor ≅
          T.toFunctor ⋙ postcompose N (y.equiv.functor.obj X).unmop) := by
  let := b.monoidal
  let ew := ModuleWeight.exact k tw
  let := RightExactModuleFunctor.abelian k B N W
  let := RestrictAction.action (F) (H)
  intro T
  obtain ⟨lin,_⟩ := b.precomposition_transitive en nn tw nw
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let := d.monoidal
  let := d.additive
  let := d.linear
  let : (F).IsEquivalence := (reversedEquivalence b.equiv).isEquivalence_functor
  let := RestrictAction.restrictionExact_isEquivalence (F) (H) (H) k
  let := precompositionLinearModuleCategory k en ew
  let G := moritaHomEquivalence k N en ew ew (faithful_of_nonzero (C := B) k nn)
  let : G.functor.Monoidal := moritaHom_monoidal k N ew
  let : G.functor.Linear k := moritaHom_linear k N ew ew
  let R := (RestrictAction.restrictionExact (F) (H) (H) k).asEquivalence
  let : R.functor.Monoidal := RestrictAction.restrictionExact_monoidal (F) (H) k
  let : R.functor.Linear k := inferInstanceAs
    ((RestrictAction.restrictionExact (F) (H) (H) k).Linear k)
  let P := reversedEquivalence (G.trans R)
  let : (G.trans R).functor.Monoidal := inferInstanceAs (G.functor ⋙ R.functor).Monoidal
  let : P.functor.Monoidal := inferInstanceAs (reversedEquivalence (G.trans R)).functor.Monoidal
  let : P.functor.Linear k := by
    constructor
    intro X Y f r
    exact Quiver.Hom.unmop_inj ((G.functor ⋙ R.functor).map_smul r f.unmop)
  let := P.inverseMonoidal
  let := CategoryTheory.Equivalence.inverseLinear k P
  let D := d.equiv.trans (T.dualEquivalence k)
  let : D.functor.Monoidal := inferInstanceAs (d.equiv.functor ⋙ (T.dualEquivalence k).functor).Monoidal
  let : D.functor.Linear k := inferInstanceAs ((d.equiv.functor ⋙ (T.dualEquivalence k).functor).Linear k)
  let := finiteMultitensorOfExact k ew
  let y : DualModel k B W E := ⟨D.trans P.symm,
    (inferInstance : (D.functor ⋙ P.inverse).Monoidal),
    Functor.additive_of_preserves_binary_products _,(inferInstance : (D.functor ⋙ P.inverse).Linear k)⟩
  refine ⟨y,fun X => ⟨?_⟩⟩
  let J := unmopFunctor _ ⋙ (rightExactModuleFunctor Zᴹᵒᵖ (H) (H) k).ι ⋙ ModuleFunctor.forget
  let u := J.mapIso (P.counitIso.app (D.functor.obj X)).symm
  let A := (d.equiv.functor.obj X).unmop.obj.toFunctor
  exact Functor.isoWhiskerRight T.toFunctor.asEquivalence.unitIso (A ⋙ T.toFunctor) ≪≫
    Functor.isoWhiskerLeft T.toFunctor u

end CatLib.RelativeSequence.DualModel
