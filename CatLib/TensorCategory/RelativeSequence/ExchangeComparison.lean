/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:15:20 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExchangeAction
public import CatLib.TensorCategory.Module.SliceTransport

/-! # Simultaneous comparison of the two arrows of the exchanged extension -/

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


variable {C D L : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} L]
    [MonoidalCategory C] [MonoidalCategory D] [Abelian L] [Linear k L] [MonoidalLeftAction C L]
    (i : C ⥤ Zᴹᵒᵖ) [i.Monoidal]
    (I : letI := RestrictAction.action i U; RightExactModuleFunctor C L U k)
    [(ExtensionLift.orbit i I).IsEquivalence]
    (j : D ⥤ E) [j.Monoidal] (c : D ⥤ DualModuleCategory C L k) [c.Monoidal]
    (K : DualModuleCategory C L k ⥤ DualModuleCategory B W k) [K.Monoidal]

/-- The same equivalence identifies the embedding monoidally and
intertwines every middle endofunctor with postcomposition. -/
theorem marked_postcomposition (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (tw : TransitiveAction B W) (nw : ∃ w : W, ¬ IsZero w)
    (u : j ⋙ d.equiv.functor ≅ c ⋙ ExtensionLift.lift i I)
    (hu : letI := d.monoidal; u.hom.IsMonoidal) :
    letI := b.monoidal
    letI := RightExactModuleFunctor.abelian k B N W
    letI := RestrictAction.action (F) (H)
    letI := RestrictAction.action i U
    letI := RestrictAction.action i (H)
    let ew := ModuleWeight.exact k tw
    ∀ (T : ModuleEquivalence Zᴹᵒᵖ U (H)) (J : ModuleFunctor C L (H)),
      SliceAction i ((K ⋙ reversedFunctor (moritaHom k N ew ew)) ⋙ dualTensorFunctor k (F) (H)) J →
      (I.obj.comp (RestrictAction.restrict i T.toModuleFunctor) ≅ J) →
      ∃ y : DualModel k B W E, letI := y.monoidal
        ∃ z : j ⋙ y.equiv.functor ≅ c ⋙ K, z.hom.IsMonoidal ∧
          ∀ X : E, Nonempty ((d.equiv.functor.obj X).unmop.obj.toFunctor ⋙ T.toFunctor ≅
            T.toFunctor ⋙ postcompose N (y.equiv.functor.obj X).unmop) := by
  let := RestrictAction.action i U
  let := b.monoidal
  let ew := ModuleWeight.exact k tw
  let := RightExactModuleFunctor.abelian k B N W
  let := RestrictAction.action (F) (H)
  intro _ T J h v
  obtain ⟨lin,_⟩ := b.precomposition_transitive en nn tw nw
  let : T.inverse.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.inverse.toModuleFunctor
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
  let := RestrictAction.action i (H)
  obtain ⟨a,ha⟩ := h.lift_along T I v
  let g := reversedFunctor (moritaHom k N ew ew)
  let r := dualTensorFunctor k (F) (H)
  let t := (T.inverse.dualEquivalence k).functor
  let P := ((reversedEquivalence G).trans (reversedEquivalence R)).trans
    (T.inverse.dualEquivalence k)
  let : P.functor.Monoidal := inferInstanceAs ((g ⋙ r) ⋙ t).Monoidal
  let : (g ⋙ r).Linear k := by
    constructor
    intro X Y f s
    exact Quiver.Hom.unmop_inj ((G.functor ⋙ R.functor).map_smul s f.unmop)
  let : P.functor.Linear k := inferInstanceAs (((g ⋙ r) ⋙ t).Linear k)
  let := P.inverseMonoidal
  let := CategoryTheory.Equivalence.inverseLinear k P
  let := finiteMultitensorOfExact k ew
  let y : DualModel k B W E := ⟨d.equiv.trans P.symm,
    (inferInstance : (d.equiv.functor ⋙ P.inverse).Monoidal),
    Functor.additive_of_preserves_binary_products _,(inferInstance : (d.equiv.functor ⋙ P.inverse).Linear k)⟩
  let a' : ExtensionLift.lift i I ≅ K ⋙ P.functor :=
    a.symm ≪≫ Functor.isoWhiskerRight (Functor.associator K g r) t ≪≫
      Functor.associator K (g ⋙ r) t
  let : a'.hom.IsMonoidal := by
    exact inferInstanceAs ((a.inv ≫ Functor.whiskerRight (Functor.associator K g r).hom t ≫
      (Functor.associator K (g ⋙ r) t).hom).IsMonoidal)
  let w : j ⋙ d.equiv.functor ≅ (c ⋙ K) ⋙ P.functor :=
    u ≪≫ Functor.isoWhiskerLeft c a' ≪≫ (Functor.associator c K P.functor).symm
  let : w.hom.IsMonoidal := by
    let : u.hom.IsMonoidal := hu
    exact inferInstanceAs ((u.hom ≫ Functor.whiskerLeft c a'.hom ≫
      (Functor.associator c K P.functor).inv).IsMonoidal)
  let z : j ⋙ y.equiv.functor ≅ c ⋙ K :=
    (Functor.associator j d.equiv.functor P.inverse).symm ≪≫
      Functor.isoWhiskerRight w P.inverse ≪≫ Functor.associator (c ⋙ K) P.functor P.inverse ≪≫
        Functor.isoWhiskerLeft (c ⋙ K) P.unitIso.symm ≪≫ (c ⋙ K).rightUnitor
  refine ⟨y,z,?_,fun X => ⟨?_⟩⟩
  · let : P.unitIso.hom.IsMonoidal := inferInstanceAs P.unit.IsMonoidal
    exact inferInstanceAs (((Functor.associator j d.equiv.functor P.inverse).inv ≫
      Functor.whiskerRight w.hom P.inverse ≫ (Functor.associator (c ⋙ K) P.functor P.inverse).hom ≫
        Functor.whiskerLeft (c ⋙ K) P.unitIso.inv ≫ (c ⋙ K).rightUnitor.hom).IsMonoidal)
  · let A := (d.equiv.functor.obj X).unmop.obj.toFunctor
    let B' := postcompose N (y.equiv.functor.obj X).unmop
    let V := unmopFunctor _ ⋙ (rightExactModuleFunctor Zᴹᵒᵖ U U k).ι ⋙ ModuleFunctor.forget
    let b' := V.mapIso (P.counitIso.app (d.equiv.functor.obj X)).symm
    let e := T.toFunctor.asEquivalence
    let f := T.inverse.toFunctor.asEquivalence
    let q : T.inverse.toFunctor ⋙ A ≅ B' ⋙ T.inverse.toFunctor :=
      Functor.isoWhiskerLeft T.inverse.toFunctor b' ≪≫
        Functor.isoWhiskerRight f.unitIso.symm (B' ⋙ T.inverse.toFunctor)
    exact Functor.isoWhiskerRight e.unitIso (A ⋙ T.toFunctor) ≪≫
      Functor.isoWhiskerLeft T.toFunctor (Functor.isoWhiskerRight q T.toFunctor) ≪≫
        Functor.isoWhiskerLeft (T.toFunctor ⋙ B') e.counitIso

end CatLib.RelativeSequence.DualModel
