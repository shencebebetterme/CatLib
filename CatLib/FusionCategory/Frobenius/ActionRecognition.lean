/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:20:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjunctionGraph
public import CatLib.FusionCategory.Frobenius.ActionExtension
public import CatLib.FusionCategory.ModuleResize

/-! # Recognizing module categories by the graph of a generator

A graph isomorphism fixes an intertwiner of the generator's action
that respects duality. Naturality on powers extends it to all objects.
The resulting module equivalence realizes the prescribed vertex map.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction ActionLink
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {X : C} [Simple X] [ExactPairing X X] {t : ℂ}
    (small : fusionFPDim ℂ X < 2) (loop : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ C))
    (step : ∀ n, TensorLink.OneNew ℂ (level X (n+2)) (level X n))
    (apart : ∀ n, ∀ f : level X n ⟶ level X (n+1), f = 0)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (level X n)))

include small loop step apart cover

private theorem module_equivalence_of_small_graph {M N : Type*}
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category.{0} N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
    [Nonempty (SimpleClass M)]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (irr : IsIndecomposableSemisimpleAction (C:=C) (M:=M))
    (e : SimpleClass M ≃ SimpleClass N)
    (adj : ∀ s u, moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s) :
    ∃ U : ModuleEquivalence C M N, ∀ i : SimpleClass M, Nonempty (U.toFunctor.obj i.rep ≅ (e i).rep) := by
  obtain ⟨E,lin,rep,T,h⟩ := equivalence_of_action_graph small loop ss tt irr e adj
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨L⟩ := Dual.leftLinear (P:=ActionLink.ofIso T) h step apart cover
  exact ⟨{ toFunctor := E.functor, linear := L },rep⟩

theorem module_equivalence_of_action_graph {M N : Type*}
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category* N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
    [Nonempty (SimpleClass M)]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (irr : IsIndecomposableSemisimpleAction (C:=C) (M:=M))
    (jrr : IsIndecomposableSemisimpleAction (C:=C) (M:=N))
    (e : SimpleClass M ≃ SimpleClass N)
    (adj : ∀ s u, moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s) :
    ∃ U : ModuleEquivalence C M N, ∀ i : SimpleClass M, Nonempty (U.toFunctor.obj i.rep ≅ (e i).rep) := by
  obtain ⟨M',_,_,_,_,_,_,F,_,ss',irr'⟩ := LinearAction.resize_semisimple ℂ C M ss irr
  obtain ⟨N',_,_,_,_,_,_,G,_,tt',_⟩ := LinearAction.resize_semisimple ℂ C N tt jrr
  let : F.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : G.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let a := SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence
  let b := SimpleClass.equivOfEquivalence G.toFunctor.asEquivalence
  let c := a.trans (e.trans b.symm)
  let : Nonempty (SimpleClass M') := Nonempty.map a.symm inferInstance
  have eq (s : SimpleClass M') : b (c s) = e (a s) := b.apply_symm_apply _
  have matchAdj (s u : SimpleClass M') :
      moduleActionMatrix ℂ X (c u) (c s) = moduleActionMatrix ℂ X u s := by
    have d : moduleActionMatrix ℂ X (b (c u)) (b (c s)) = _ :=
      G.moduleActionMatrix_map ℂ X (c s) (c u)
    rw [eq,eq,adj] at d
    exact d.symm.trans (F.moduleActionMatrix_map ℂ X s u)
  obtain ⟨U,hU⟩ := module_equivalence_of_small_graph small loop step apart cover ss' tt' irr' c matchAdj
  refine ⟨F.inverse.trans (U.trans G),fun i => ?_⟩
  obtain ⟨j,rfl⟩ := a.surjective i
  have iso : F.inverse.toFunctor.obj (a j).rep ≅ j.rep :=
    F.inverse.toFunctor.mapIso (SimpleClass.mapRepIso F.toFunctor j) ≪≫
      (F.toFunctor.asEquivalence.unitIso.app _).symm
  exact ⟨G.toFunctor.mapIso (U.toFunctor.mapIso iso ≪≫ (hU j).some) ≪≫
    (SimpleClass.mapRepIso G.toFunctor (c j)).symm ≪≫ eqToIso (congrArg SimpleClass.rep (eq j))⟩

end CatLib
